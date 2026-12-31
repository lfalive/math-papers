"""Exact high-row small-prime supply. Run with Python, NumPy and NVIDIA NVRTC.
Example: python HighRows.py 34 40 high.json  (bands 34 through 40 inclusive).
"""
from pathlib import Path
import sys, time, json, ctypes as C, math, argparse
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import GoldEnergy as ge
N=1<<26
H=N//2
P=469762049
def require(b,*msg):
    if not b:raise RuntimeError(msg)

def source():
    old=ge.P
    try:
        ge.P=P
        code=ge.source(N,H).decode().split('// Last layer')[0]
        code=code.replace('167772161u',str(P)+'u')
        scale=pow(2,32,P)*pow(N,-1,P)%P
        code+=(HERE/'HighRows.cu').read_text().replace('@SCALE@',ge.pair(scale))
        return code.encode()
    finally:
        ge.P=old

class Survey:
    def kernel(self,key,blocks,*ptr):
        if key not in self.func:
            f=ge.V()
            ge.api(ge.cuda.cuModuleGetFunction,C.byref(f),self.mod,key.encode())
            self.func[key]=f
        args=(ge.V*len(ptr))(*(C.addressof(p) for p in ptr))
        ge.api(ge.cuda.cuLaunchKernel,self.func[key],blocks,1,1,256,1,1,0,None,args,None)
    def clear(self,p,size):
        ge.api(ge.cuda.cuMemsetD8_v2,p,0,C.c_size_t(size))
    def sieve(self,j,mask,data):
        self.clear(mask,H//8)
        if j==0:ge.put(mask,np.array([1],np.uint32))
        count=int(np.searchsorted(self.ps,math.isqrt((j+1)*N-1),side='right'))
        begin=0
        for stop,step in [(32,16384),(256,2048),(2048,256),(16384,32),(count,4)]:
            end=min(stop,count)
            if begin<end:
                # All group sizes except the last are potentially rounded up to
                # a whole CUDA block. Pass the group end to the kernel.
                self.kernel('sieve',((end-begin)*step+255)//256,mask,self.pr,C.c_uint(end),
                            C.c_uint(begin),C.c_uint(step),C.c_ulonglong(j*N+1))
                begin=end
        ge.put(self.stats,np.array([0,0,2**64-1,0],np.uint64))
        self.kernel('init',H//256,data,mask,self.stats)
        for i in ['f1','f2','f3']:self.kernel(i,N//4096,data,self.wf)
    def __init__(self,last):
        ge.initialize()
        self.func={}
        self.mod=ge.compile_module(source())
        self.wf,self.wi=(ge.alloc(N*8) for _ in range(2))
        root=pow(3,(P-1)//N,P)
        require(pow(root,N//2,P)==P-1)
        powers=ge.alloc(np.array([pow(root,i*step,P) for step in (1,8192) for i in range(8192)],np.uint32))
        self.kernel('roots',N//256,self.wf,self.wi,powers)
        self.stats=ge.alloc(32)
        self.ps=np.flatnonzero(ge.primebits((math.isqrt(last*N)+1)//2)).astype(np.uint32)*2+1
        self.pr=ge.alloc(self.ps)
        self.a,self.b,self.data,self.last=(ge.alloc(N*4) for _ in range(4))
        self.tail=ge.alloc(H*4)
        self.ma,self.mb,*self.ring=[ge.alloc(H//8) for _ in range(5)]
        self.sizes=[]
        for j,(x,y) in enumerate(((self.ma,self.a),(self.mb,self.b))):
            self.sieve(j,x,y)
            self.kernel('save',N//256,y,self.wf)
            self.sizes.append(int(ge.get(self.stats,np.empty(1,np.uint64))[0]))
            # Verify all low prime bits by an independent CPU sieve.
            z=ge.get(x,np.empty(H//8,np.uint8))
            ref=ge.primebits((j+1)*H)[j*H:]
            require(np.array_equal(z,np.packbits(1-ref,bitorder='little')),j,'prime bits')
    def start(self,first):
        self.clear(self.last,N*4)
        self.clear(self.tail,H*4)
        self.t=first-2
        self.prev=0
        self.block(False)
        self.block(False)
    def block(self,report=True):
        x=self.data
        t=self.t
        mask=self.ring[t%3]
        self.sieve(t,mask,x)
        self.kernel('step',N//256,x,self.last,self.a,self.b,self.wf,self.wi)
        for i in ['i3','i2','i1']:self.kernel(i,N//4096,x,self.wi)
        self.kernel('result',H//256,x,self.tail,self.stats)
        if report:self.kernel('direct',H//32//256,self.ma,self.mb,mask,
                             self.ring[(t-1)%3],self.ring[(t-2)%3],self.stats)
        cnt,mass,best,exact=map(int,ge.get(self.stats,np.empty(4,np.uint64)))
        value,r=divmod(best,2**32)
        require(mass==cnt*self.sizes[0]+self.prev*self.sizes[1],t,cnt,mass)
        if report:require(exact==value,t,r,value,exact)
        self.prev=cnt
        self.t+=1
        return value,t*N+2*r+2,cnt
def run(low,high,out,limit):
    require(34<=low<=high<=48)
    require(not out.exists(),out)
    first=2**low//N-1
    stop=2**(high+1)//N
    if limit:stop=min(stop,first+limit)
    start=time.perf_counter()
    worker=Survey(stop)
    worker.start(first)
    print('low endpoints',worker.sizes,'setup',round(time.perf_counter()-start,2),flush=True)
    info={'modulus':P,'length':N,'small_primes':worker.sizes,'blocks':[]}
    base=time.perf_counter()
    for t in range(first,stop):
        value,witness,count=worker.block()
        info['blocks'].append([t,value,witness,count])
        if t==first or (t+1)&t==0 or t%256==254 or t==stop-1:
            elapsed=time.perf_counter()-base
            print('blocks',t+1-first,'through',(t+1)*N,'min',min(item[1:3] for item in info['blocks']),
                  'sec',round(elapsed,2),'ms/block',round(1000*elapsed/(t+1-first),2),flush=True)
            tmp=out.with_suffix('.writing')
            tmp.write_text(json.dumps(info),encoding='utf8')
            tmp.replace(out)
if __name__=='__main__':
    q=argparse.ArgumentParser(description=__doc__)
    q.add_argument('low',type=int)
    q.add_argument('high',type=int)
    q.add_argument('out',type=Path)
    q.add_argument('--limit',type=int)
    a=q.parse_args()
    run(a.low,a.high,a.out,a.limit)
