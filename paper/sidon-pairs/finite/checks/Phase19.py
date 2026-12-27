"""Three-row bounds using cyclic cosine coefficients on the lattice of step 6.
Run after SmallRows and Parity19. The transforms and their precision bounds
are described in Phase19.md. Requires the same GPU setup as GoldEnergy.
"""
import ctypes as C
from pathlib import Path
import math, sys, time
import numpy as np
from scipy.fft import rfft, irfft
sys.path.insert(0,str(Path(__file__).resolve().parent))
import GoldEnergy as drv
from GoldEnergy import V,api,put,get,alloc
from Score19 import weights
from SmallRows import points
N=1<<19
BATCH=24

def roots():
    Q=1<<120
    a,b=0,Q
    for _ in range(17):
        a=math.isqrt((Q+a)*(Q//2))
        b=(b*Q)//(2*a)
    x,y=Q,0
    table=np.empty((N,2),np.int64)
    for i in range(N):
        table[i]=((x+(1<<70))>>71,(y+(1<<70))>>71)
        x,y=(x*a-y*b)>>120,(x*b+y*a)>>120
    assert abs(x-Q)+abs(y)<(1<<50)
    return table.astype(np.float64)/(1<<49)

def reference(pr,j,m,u):
    x=points(pr,j)
    assert len(x)==m and np.all(x%3==x[0]%3)
    f=np.abs(rfft(np.bincount(x//3,minlength=N))/m)**3
    k=np.arange(N//2+1)
    p=irfft(f*u)
    q=irfft(f[np.minimum(2*k,N-2*k)]/(u*u))
    return np.array([p[0],q[0],p[1:87382].max(),q[1:87382].max()])*1e12

class Run:
    def __init__(self,pr,u):
        tw=roots()
        self.mod=drv.compile_module(Path(__file__).with_suffix('.cu').read_bytes())
        self.F={}
        for name in ('rows','first','second','last','pack'):
            f=V()
            api(drv.cuda.cuModuleGetFunction,C.byref(f),self.mod,name.encode())
            self.F[name]=f
        self.ptr=[alloc(x) for x in (pr,tw,np.r_[u,u[-2:0:-1]],N*BATCH*16,N*BATCH*8,BATCH*8,BATCH*4,BATCH*16)]
    def stop(self):
        for ptr in self.ptr:api(drv.cuda.cuMemFree_v2,ptr)
        api(drv.cuda.cuModuleUnload,self.mod)
    def batch(self,js,m):
        pr,w,u,X,F,J,T,D=self.ptr
        n=len(js)
        assert 0<n<=BATCH and len(m)==n and np.all(m>=4222)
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
        assert int(z.max())<50000000
        return z

def verify(path,full=False):
    s=weights(path)
    row=np.load(path/'row19.npy')
    a=np.load(Path(__file__).with_name('PhaseWeights19.npy'),allow_pickle=False)
    assert a.shape==(N//2+1,) and a.dtype==np.uint16 and 1024<=a.min()<=a.max()<=16384
    u=a.astype(float)/4096
    pr=drv.primebits(N);pr[1]=0
    drv.initialize()
    run=Run(pr,u)
    start=time.perf_counter()
    try:
        choices=np.flatnonzero(s>=0)
        t=choices[np.linspace(0,len(choices)-1,BATCH).astype(int)]
        sample=run.batch(t+N//2,row[t,0])
        for j,r in zip(t,sample):
            v=reference(pr,int(j+N//2),int(row[j,0]),u)
            assert np.max(np.abs(v-r))<1.001,(j,r,v)
        print('sample OK',sample[:2],time.perf_counter()-start,flush=True)
        if not full:return
        table=np.zeros((N//2,4),np.uint32)
        for flag in (True,False):
            indices=np.flatnonzero((s>=0)&((s>=17)==flag))
            best=0
            for pos in range(0,len(indices),BATCH):
                k=indices[pos:pos+BATCH]
                z=run.batch(k+N//2,row[k,0]);table[k]=z
                mx=int((z @ np.array([2,1,2,1],np.int64)).max())
                best=max(mx,best)
                if pos%6144==0 or pos+BATCH>=len(indices):
                    print(flag,pos,len(indices),best/6e6,round(time.perf_counter()-start,3),flush=True)
            assert best+6000<=(75900000 if flag else 70800000)
        np.save(path/'phase19.npy',table)
    finally:run.stop()
    # Use exactly the integer half-row computation from PaletteRows.
    import PaletteRows
    half=PaletteRows.energyplus()
    np.save(path/'half19.npy',half)
    from PhaseBounds import verify_rows,verify_loss
    verify_loss()
    verify_rows(path)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify(Path(sys.argv[1]),'--full' in sys.argv)
