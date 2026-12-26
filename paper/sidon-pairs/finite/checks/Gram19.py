"""Cross-target prime incidence in band 19, using the same modular transform as GoldEnergy."""
from pathlib import Path
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import GoldEnergy as ge
import numpy as np
from scipy.fft import rfft,irfft
N=1<<20
n=N//2
b=n//4
m0=4222
def source(length,bound):
    p=base(length,bound).decode()
    p=p.replace('INL U square_mont(U a)', 'INL U product_mont(U a,U z)').replace('q=a*a*PINV','q=a*z*PINV').replace('__umulhi(a,a)','__umulhi(a,z)')
    # Store the prime indicator's spectrum once and use it on every row.
    p=p.replace('INL void middle(U *array','INL void middle(U *spectrum,bool save,U *array')
    p=p.replace('for(int k=0;k<8;k++) c[rev<8>(k)]=square_mont(b[k]);','''for(int k=0;k<8;k++){
            U offs=(blockIdx.x%(N/(32*M)))*(32*M)+row*M+a*8+k;
            if(save)spectrum[offs]=b[k];
            c[rev<8>(k)]=product_mont(b[k],save?b[k]:spectrum[offs]);
        }''')
    p=p.replace('void mid(U *X','void mid(U *spectrum,U save,U *X').replace('middle<NN>(X,w','middle<NN>(spectrum,save,X,w')
    p=p[:p.index('__global__ void energy')]+r'''
__global__ void energy(U *data,L *sum,U *peak,L *mass,const U *js,L *cubes,L *over,const U *cnt,const U *sizes){
    U tid=blockIdx.x*blockDim.x+threadIdx.x;
    U row=tid/NN;
    U x=mulw(data[tid],make_uint2(@F@));
    x=x<P?x:x-P;
    U j=js[row],h=tid%NN+1;
    U acc=x,d=0;
    L beta=0,exc=0;
    if(h>=NN/4 && h<NN/2 && h!=j && h%3==j%3){
        beta=(L(x)*1000000+cnt[row]-1)/cnt[row];
        if(h<j){
            L den=L(cnt[row])*sizes[h-NN/4];
            d=(L(x)*4222000000ull+den-1)/den;
            exc=(d>330000)?d-330000:0;
        }
    }
    #pragma unroll
    for(int h=16;h;h>>=1) {
        beta=max(beta,__shfl_down_sync(~0u,beta,h));
        d=max(d,__shfl_down_sync(~0u,d,h));
        acc+=__shfl_down_sync(~0u,acc,h);
        exc+=__shfl_down_sync(~0u,exc,h);
    }
    if((threadIdx.x&31)==0){
        atomicMax(peak+row,d);
        atomicMax(sum+row,beta);
        atomicAdd(over+row,exc);
        atomicAdd(mass+row,(L)acc);
    }
}
}
'''
    return p.replace('@F@',ge.pair(pow(2,32,ge.P)*pow(length,-1,ge.P)%ge.P)).encode()

base=ge.source
class Cross(ge.Run):
    def kernel(self,key,blocks,*ptr):
        C=ge.C
        pars=(ge.V*len(ptr))(*(C.addressof(p) for p in ptr))
        ge.api(ge.cuda.cuLaunchKernel,self.F[key],blocks,1,1,256,1,1,0,None,pars,None)
    def forward(self,total,save=False):
        self.kernel('forward1',total//4096,self.data,self.w)
        self.kernel('forward2',total//4096,self.data,self.w)
        self.kernel('mid',total//2048,self.spectrum,ge.C.c_uint(int(save)),self.data,self.w,self.wi)
    def __init__(self,pr,sizes,bs=48):
        ge.source=source
        try:super().__init__(N,b,bs,pr)
        finally:ge.source=base
        self.sizes=ge.alloc(sizes.astype(np.uint32))
        self.spectrum=ge.alloc(N*4)
        self.pcount=int(pr.sum())
        ge.put(self.data,np.pad(pr.astype(np.uint32),(0,n)))
        self.forward(N,True)
    def stop(self):
        for p in (self.sizes,self.spectrum):ge.api(ge.cuda.cuMemFree_v2,p)
        super().stop()
    def rows(self,js):
        count=len(js)
        assert count<=self.bs
        total=N*count
        ge.put(self.js,np.asarray(js,dtype=np.uint32))
        for x,sz in [(self.value,8),(self.cnt,4),(self.peak,4),(self.mass,8),(self.over,8)]:
            ge.api(ge.cuda.cuMemsetD8_v2,x,0,ge.C.c_size_t(count*sz))
        self.kernel('rows',total//256,self.data,self.pr,self.js,self.cnt)
        self.forward(total)
        self.kernel('inverse2',total//4096,self.data,self.wi)
        self.kernel('inverse1',total//4096,self.data,self.wi)
        self.kernel('energy',total//256,self.data,self.value,self.peak,self.mass,self.js,self.third,self.over,self.cnt,self.sizes)
        counts=ge.get(self.cnt,np.empty(count,np.uint32))
        assert np.array_equal(ge.get(self.mass,np.empty(count,np.uint64)),counts.astype(np.uint64)*self.pcount)
        return np.stack((counts,ge.get(self.value,np.empty(count,np.uint64)),ge.get(self.peak,np.empty(count,np.uint32)),ge.get(self.over,np.empty(count,np.uint64))),axis=1)
def reference(j,pr,sizes):
    x=np.flatnonzero(pr[:b]&pr[j-1:j-1-b:-1])
    y=np.r_[x,j-1-x]
    t=np.rint(irfft(rfft(np.bincount(y,minlength=N))*rfft(pr,N))).astype(np.int64)[n//2-1:n-1]
    assert t[j-n//2]==len(y)
    h=np.arange(n//2,n)
    t[(h==j)|(h%3!=j%3)]=0
    den=len(y)*sizes.astype(np.int64)
    d=np.where(h<j,(4222000000*t+den-1)//den,0)
    return len(y),(t.max()*1000000+len(y)-1)//len(y),d.max(),np.maximum(d-330000,0).sum()
def run(sizes,short=False):
    pr=ge.primebits(n);pr[1]=0
    ge.initialize()
    r=Cross(pr,sizes)
    ar=np.arange(n//2,n);ar=ar[ar%3!=0]
    a=np.empty((len(ar),4),np.uint64)
    start=time.perf_counter()
    if short: ar=np.array([262144,262337,427751,522788])
    for t in range(0,len(ar),r.bs):
        js=ar[t:t+r.bs]
        v=r.rows(js)
        assert np.array_equal(v[:,0],sizes[js-n//2])
        a[t:t+len(js)]=v
        if short or t%(r.bs*512)==0:
            for k in (range(len(js)) if short else [0]):
                ref=reference(js[k],pr,sizes)
                assert tuple(v[k])==ref,(v[k],ref)
            print(t,round(time.perf_counter()-start,2),a[:t+len(js),1:].max(0),flush=True)
    r.stop()
    return a
def verify(sizes,tab,folder=None):
    assert sizes.shape==(n//2,) and np.array_equal(sizes,tab[:,0])
    res=run(sizes)
    peak={}
    for j,(m,_,q,_,_) in enumerate(tab,n//2):
        if j%3:
            m,q=int(m),int(q)
            peak[m]=max(q,peak.get(m,0))
    for m,q in peak.items():
        assert all(10000*m0*(q+v)<=2926*m*t for t,v in peak.items())
    for m,ratio,overlap,_ in res:
        assert m0*int(ratio)<=485000*int(m)
        assert int(overlap)<=378000
    if folder is not None:np.save(folder/'gram19.npy',res)
    print('PASS',len(res),'nonzero rows, shared endpoints and coupled triple coefficients')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    path=Path(sys.argv[1])
    verify(np.load(path/'row19.npy')[:,0],np.load(path/'moment19.npy'),path)
