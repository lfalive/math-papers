"""Band 17 cosine cap in coordinates (p-1)/2. See Deletion.md."""
import sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import numpy as np
from scipy.fft import rfft,irfft
from contextlib import ExitStack
import GoldEnergy as drv
from GoldEnergy import V, api, C, alloc, get, put
from Phase19 import N, BATCH, roots
from SmallRows import points

def generate(pr):
    n=len(pr)
    # Selection affects the proof only through bounds checked on the full band.
    sel=list(range(n//2,n,n//64))+list(range(n//2+1,n//2+130,2))
    a=np.zeros(N//2+1)
    for j in sel:
        x=points(pr,j)
        a+=np.abs(rfft(np.bincount(x,minlength=N))/len(x))**3
    a=a/len(sel)+1e-5
    ii=np.minimum(np.arange(0,N+1,2),np.arange(N,-1,-2))
    return np.rint(np.clip(np.cbrt(a[ii]/a),.25,4)*4096).astype(np.uint16)

def kernel(n):
    path=Path(drv.__file__).with_name('Phase19.cu')
    s=path.read_text()
    def replace(a,b):
        nonlocal s
        assert s.count(a)==1
        s=s.replace(a,b)
    replace('x=3*(i%N)+(2*(j-1))%3','x=i%N')
    replace('x<N/4 || y<N/4',f'x<{n//4} || y<{n//4}')
    replace('j<=87381',f'j<{n//2}')
    replace('fabs(x)<100 && fabs(y)<100','fabs(x)<2000 && fabs(y)<2000')
    return s.encode()

class Phase:
    def __init__(self,pr,u):
        tw=roots()
        with ExitStack() as pending:
            self.mod=drv.compile_module(kernel(len(pr)))
            pending.callback(api,drv.cuda.cuModuleUnload,self.mod)
            self.F={}
            for name in ('rows','first','second','last','pack'):
                f=V()
                api(drv.cuda.cuModuleGetFunction,C.byref(f),self.mod,name.encode())
                self.F[name]=f
            self.ptr=[]
            for x in (pr,tw,np.r_[u,u[-2:0:-1]],N*BATCH*16,N*BATCH*8,BATCH*8,BATCH*4,BATCH*16):
                ptr=alloc(x)
                pending.callback(api,drv.cuda.cuMemFree_v2,ptr)
                self.ptr.append(ptr)
            self.stack=pending.pop_all()
    def stop(self):
        self.stack.close()

    def batch(self,js,m):
        pr,w,u,X,F,J,T,D=self.ptr
        n=len(js)
        assert 0<n<=BATCH and len(m)==n and np.all(m>=1278)
        put(J,np.array([js,m],np.uint32).T.copy())
        for p,b in ((T,4*n),(D,16*n)):api(drv.cuda.cuMemsetD8_v2,p,0,C.c_size_t(b))
        def fire(name,blocks,*args):
            params=(V*len(args))(*(C.addressof(p) for p in args))
            api(drv.cuda.cuLaunchKernel,self.F[name],blocks,1,1,128,1,1,0,None,params,None)
        fire('rows',N*n//128,X,pr,J,T)
        for p in (0,1):
            if p:fire('pack',N*n//128,X,F,u)
            fire('first',N*n//2048,X,w)
            fire('second',N*n//1024,X,w)
            fire('last',N*n//1024,X,w,F,D,C.c_uint(p))
        assert np.array_equal(get(T,np.empty(n,np.uint32)),m)
        z=get(D,np.empty((n,4),np.uint32))
        assert int(z.max())<2000000000
        return z

def reference(pr,j,u):
    n=len(pr)
    x=points(pr,j)
    f=abs(rfft(np.bincount(x,minlength=N))/len(x))**3
    ii=np.minimum(np.arange(0,N+1,2),np.arange(N,-1,-2))
    p,b=irfft(f*u),irfft(f[ii]/(u*u))
    return np.array([p[0],b[0],p[1:n//2].max(),b[1:n//2].max()])*1e12

def run():
    k=17
    n=1<<k
    pr=drv.primebits(n)
    pr[1]=0
    sizes=np.fromiter((len(points(pr,j)) for j in range(n//2,n)),dtype=np.int64)
    assert int(sizes.min())>=1278
    coefficient=generate(pr)
    assert N==(1<<19) and coefficient.shape==(N//2+1,)
    assert 1024<=coefficient.min()<=coefficient.max()<=16384
    u=coefficient.astype(float)/4096
    run=Phase(pr,u)
    start=time.perf_counter()
    try:
        t=np.linspace(0,n//2-1,BATCH,dtype=int)
        sample=run.batch(t+n//2,sizes[t])
        for j,r in zip(t,sample):
            v=reference(pr,int(j+n//2),u)
            assert np.max(np.abs(v-r))<1.001,(j,r,v)
        print('sample OK',sample[:2],time.perf_counter()-start,flush=True)
        table=np.zeros((n//2,4),np.uint32)
        for pos in range(0,n//2,BATCH):
            h=np.arange(pos,min(pos+BATCH,n//2))
            table[h]=run.batch(h+n//2,sizes[h])
            if pos%6144==0 or pos+BATCH>=n//2:
                best=int((table @ np.array([2,1,2,1],np.int64)).max())
                print(k,pos,n//2,best/6e6,round(time.perf_counter()-start,3),flush=True)
        assert best+6000<=534*600000
        print('PASS phase',k,best)
    finally:run.stop()


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    drv.initialize()
    run()
