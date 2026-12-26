from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import GoldEnergy as drv
from GoldEnergy import HERE, api, V, put, get, alloc, primebits
import ctypes as C, math, time, argparse
import numpy as np

def roots(N):
    Q=1<<100
    assert N>=4 and N&(N-1)==0
    a,b=0,Q
    for _ in range(N.bit_length()-3):
        a=math.isqrt((Q+a)*(Q//2))
        b=(b*Q)//(2*a)
    x,y=Q,0
    table=np.empty((N,2),np.int32)
    for i in range(N):
        table[i]=((x+(1<<69))>>70,(y+(1<<69))>>70)
        x,y=(x*a-y*b)>>100,(x*b+y*a)>>100
    assert abs(x-Q)+abs(y)<(1<<46)
    return table
def source(N,bound,ws):
    body=[]
    for m in [16,8,4,2]:
        body.append(f'if constexpr (K>={m}) {{')
        for j in range(0,16,m):
            body.append(f'if constexpr (K>{j}) {{')
            for k in range(m//2):
                a,b=j+k,j+k+m//2
                x,y=ws[N//m*k]
                expr='t' if k==0 else f'mulv(t,make_int2({x},{y}))'
                body.append(f'{{V u=v[{a}],z=v[{b}],t=minusv(u,z);v[{a}]=plusv(u,z);v[{b}]={expr};}}')
            body.append('}')
        body.append('}')
    return (f'#define NN {N}\n#define BOUND {bound}\n'+
        (HERE/'GoldCubic.cu').read_text().replace('@BODY@','\n'.join(body))).encode()

class Cubic:
    def __init__(self,N,bound,bs,pr):
        self.N,self.bs=N,bs
        tw=roots(N)
        self.mod=drv.compile_module(source(N,bound,tw))
        self.F={}
        for name in ['rows','forward1','forward2','measure']:
            f=V()
            api(drv.cuda.cuModuleGetFunction,C.byref(f),self.mod,name.encode())
            self.F[name]=f
        self.w=alloc(tw)
        self.pr=alloc(pr);self.js=alloc(bs*4);self.cnt=alloc(bs*4)
        self.data=alloc(bs*N*8);self.value=alloc(bs*8);self.even=alloc(bs*8);self.err=alloc(4)
    def stop(self):
        for ptr in [self.w,self.pr,self.js,self.cnt,self.data,self.value,self.even,self.err]:
            api(drv.cuda.cuMemFree_v2,ptr)
        api(drv.cuda.cuModuleUnload,self.mod)
    def run(self,js):
        n=len(js)
        assert 0<n<=self.bs and self.N*n<2**32
        put(self.js,np.asarray(js,dtype=np.uint32))
        for x,sz in [(self.value,8*n),(self.cnt,4*n),(self.even,8*n),(self.err,4)]:
            api(drv.cuda.cuMemsetD8_v2,x,0,C.c_size_t(sz))
        total=self.N*n
        def kernel(key,b,*ptr):
            pars=(V*len(ptr))(*(C.addressof(p) for p in ptr))
            api(drv.cuda.cuLaunchKernel,self.F[key],b,1,1,256,1,1,0,None,pars,None)
        kernel('rows',total//256,self.data,self.pr,self.js,self.cnt)
        kernel('forward1',total//4096,self.data,self.w)
        kernel('forward2',total//4096,self.data,self.w)
        kernel('measure',total//(32*(self.N//16384)),self.data,self.w,self.value,self.even,self.err)
        counts=get(self.cnt,np.empty(n,np.uint32))
        if get(self.err,np.empty(1,np.uint32))[0] or not np.all((counts>=(7690 if self.N==1<<20 else 13882)) & (counts<=(35000 if self.N==1<<20 else 110000))):
            raise ValueError('outside rounding certificate')
        return counts,get(self.value,np.empty(n,np.uint64)),get(self.even,np.empty(n,np.uint64))
def reference(pr,j,b,N):
    from scipy.fft import rfft
    a=np.flatnonzero(pr[:b]&pr[j-1:j-1-b:-1])
    w=np.bincount(np.concatenate((a,j-1-a))%N,minlength=N)
    c=np.abs(rfft(w))**3
    return int(w.sum()),2*c.sum()-c[0]-c[-1],2*c[::2].sum()-c[0]-c[-1]
def check(full=False,save=None,pause=0.0,band=21):
    if not __debug__:raise RuntimeError("Assertions required")
    drv.initialize()
    N=1<<band;pr=primebits(N);b=N//4;bs=32
    run=Cubic(N,b,bs,pr)
    js=np.linspace(N//2,N-1,bs).astype(np.uint32)
    got=run.run(js)
    for i in (0,2,7,12,19,24,30,31):
        a,b1,c1=reference(pr,int(js[i]),b,N)
        e1=abs(got[1][i]/b1-1);e2=abs(got[2][i]/c1-1)
        print(int(js[i]),a,'deviations',round(e1,9),round(e2,9),flush=True)
        if got[0][i]!=a or max(e1,e2)>1.e-4:raise ValueError('reference mismatch')
    if full:
        start=time.perf_counter()
        tab=np.empty((N//2,3),np.uint64)
        for j in range(N//2,N,bs):
            m,g,h=run.run(np.arange(j,j+bs,dtype=np.uint32))
            tab[j-N//2:j-N//2+bs]=np.array([m,g,h]).T
            if pause:time.sleep(pause)
            if (j+bs)%65536==0:
                t=j+bs-N//2
                upper=np.maximum(tab[:t,1],2*tab[:t,2])/tab[:t,0].astype(float)**3/N
                print('count',t,'time',round(time.perf_counter()-start,1),'max x 1e6',
                     round(1e6*upper.max(),8),'at',N+int(upper.argmax())*2,flush=True)
        if save:np.save(save,tab)
        v=0
        for k in range(N//2):
            if max(int(tab[k,1]),2*int(tab[k,2]))*int(tab[v,0])**3>max(int(tab[v,1]),2*int(tab[v,2]))*int(tab[k,0])**3:
                v=k
        print('maximum',N+2*v,tab[v].tolist(),flush=True)
        if max(int(tab[v,1]),2*int(tab[v,2]))*10**8>(882 if band==20 else 440)*N*int(tab[v,0])**3:
            raise ArithmeticError('proxy third moment above target')
    run.stop()
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true')
    p.add_argument('--save')
    p.add_argument('--pause',type=float,default=0.0)
    p.add_argument("--band",type=int,choices=[20,21],default=21)
    opt=p.parse_args()
    check(opt.full,opt.save,opt.pause,opt.band)
