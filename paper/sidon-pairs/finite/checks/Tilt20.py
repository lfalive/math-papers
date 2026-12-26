"""Weighted absolute cubic moments and the 3x-i prime count, band 20."""
from pathlib import Path
import sys,os
sys.path.insert(0,str(Path(__file__).resolve().parent))
import GoldCubic as gc
from GoldCubic import drv,api,alloc,put,get,C,V,primebits
import numpy as np, time, argparse
from scipy.fft import rfft
N=1<<20
S=N//2
def proposal(pr):
    # Floats are used for choosing weights only. Their optimality does not enter the proof.
    seeds={1050818:27,1050866:22,1048576:19,1048588:10,2097152:6,1572866:5,2014238:5,1048582:3}
    t=np.zeros(N)
    for n,h in seeds.items():
        x=points(pr,n//2)
        y=(np.abs(rfft(np.bincount(x,minlength=N)))/len(x))**3
        t+=h*np.r_[y[:-1],y[-1:0:-1]]
    t+=2e-4
    w=np.cbrt(np.tile(t[::2],2)/t)
    return np.clip(np.rint(512*w),238,1460).astype(np.int64)
def weights(w):
    assert w.shape==(N,) and w.dtype==np.int64 and np.all((238<=w)&(w<=1460))
    t=(512**3+w*w-1)//(w*w)
    c=2*w
    c[::2]+=t[:S]+t[S:]
    c=(c+2)//3
    assert np.all((0<c)&(c<=2600))
    return c.astype(np.uint32)
def points(pr,j):
    b=N//4
    z=np.flatnonzero(pr[:b]&pr[j-1:j-1-b:-1])
    return np.r_[z,j-1-z]
def source(tw,n=N):
    s=gc.source(N,n//4,tw).decode()
    for old,new in [
        ('V v,U *err','V v,U *err,U bits'),
        ('(a>>42)|(b<<22)','(a>>bits)|(b<<(64-bits))'),
        ('U *cnt){','U *cnt,U *hits){'),
        ('U j=js[row],','U sh=js[row]>>24; U j=js[row]&0xffffffu,'),
        ('X[tid]=make_int2(q<<14,0);','''X[tid]=make_int2(q<<sh,0);
    U a=3*i+1-j, h0=(q && a<4*BOUND && pr[a])?1:0;
    for(int h=16;h;h>>=1) h0+=__shfl_down_sync(~0u,h0,h);
    if((threadIdx.x&31)==0 && h0) atomicAdd(hits+row,h0);'''),
        ('L *even,U *err','const U *coef,U *err,const U *js,L *moments'),
        ('L value=0;', '''L value=0,plain=0;
    const U sh=js[blockIdx.x/512]>>24;
    U z=(blockIdx.x*32+row)%16384, low=z/128+128*(z%128);'''),
        ('value+=cube(b[k],err);','{L amount=cube(b[k],err,3*sh);value+=amount*coef[low+16384*(a+J*rev<8>(k))];plain+=amount;}'),
        ('value+=__shfl_down_sync(~0u,value,h);','{value+=__shfl_down_sync(~0u,value,h);plain+=__shfl_down_sync(~0u,plain,h);}'),
        ('if((blockIdx.x/(128/32))%2==0) atomicAdd(even+item,value);','atomicAdd(moments+2*item,plain);if((blockIdx.x/4)%2==0) atomicAdd(moments+2*item+1,plain);')]:
        assert s.count(old)==1,old
        s=s.replace(old,new)
    return s.encode()
class Tilt:
    def __init__(self,pr,c,bs):
        self.bs=bs
        tw=gc.roots(N)
        self.mod=drv.compile_module(source(tw,len(pr)))
        self.F={}
        for name in ['rows','forward1','forward2','measure']:
            f=V()
            api(drv.cuda.cuModuleGetFunction,C.byref(f),self.mod,name.encode())
            self.F[name]=f
        self.ptr=[alloc(x) for x in [tw,pr,c,bs*4,bs*4,bs*4,bs*N*8,bs*8,4,bs*16]]
    def stop(self):
        for ptr in self.ptr:api(drv.cuda.cuMemFree_v2,ptr)
        api(drv.cuda.cuModuleUnload,self.mod)
    def run(self,js,expect,extra=False,*,small_endpoints=False):
        n=len(js)
        w,pr,c,jp,cnt,hits,data,value,err,mom=self.ptr
        assert 0<n<=self.bs and N*n<2**32
        if small_endpoints:
            # UpperRows uses a separate error bound for lengths below 700.
            assert extra and np.all((350<=expect)&(expect<20000))
        else:
            assert np.all(((700 if extra else 7690)<=expect)&(expect<=35000))
        sh=np.where(expect<=16000,17,np.where(expect<=32000,16,15))
        if extra:
            sh=np.where(expect<=1000,21,np.where(expect<=2000,20,np.where(expect<=4000,19,np.where(expect<=8000,18,sh))))
        put(jp,np.asarray(js+(sh<<24),dtype=np.uint32))
        for x,sz in [(value,8*n),(cnt,4*n),(hits,4*n),(err,4),(mom,16*n)]:
            api(drv.cuda.cuMemsetD8_v2,x,0,C.c_size_t(sz))
        def kernel(key,b,*ptr):
            pars=(V*len(ptr))(*(C.addressof(p)for p in ptr))
            api(drv.cuda.cuLaunchKernel,self.F[key],b,1,1,256,1,1,0,None,pars,None)
        kernel('rows',N*n//256,data,pr,jp,cnt,hits)
        kernel('forward1',N*n//4096,data,w)
        kernel('forward2',N*n//4096,data,w)
        kernel('measure',n*512,data,w,value,c,err,jp,mom)
        counts=get(cnt,np.empty(n,np.uint32))
        assert not get(err,np.empty(1,np.uint32))[0] and np.array_equal(counts,expect)
        out=np.array([counts,get(value,np.empty(n,np.uint64)),get(hits,np.empty(n,np.uint32))]).T
        if extra:return np.c_[out,get(mom,np.empty((n,2),np.uint64))]
        return out
def check(rowfile,full,save):
    assert __debug__
    table=np.load(rowfile)
    assert table.shape==(S,5)
    m=table[:,0]
    for line in table:
        M,A,peak,B,Z=map(int,line)
        assert 7690<=M<=35000 and 10**8*A<=468*M**4
        assert 10**16*B<=556**2*M**6
        assert 10000*Z<=1035*1000*M*M
    assert m.shape==(S,)
    drv.initialize()
    pr=primebits(N);bs=32
    c=weights(proposal(pr))
    assert c.max()<=1650
    print('max weight',int(c.max()))
    run=Tilt(pr,c,bs)
    js=np.linspace(S,N-1,bs).astype(np.int64)
    js[1:8]=np.array([1639424,1061060,1050818,1050866,2014238,1782038,1048588])//2
    js[8]=S+int(m.argmax())
    rows=run.run(js,m[js-S])
    for j,(M,Q,H) in zip(js,rows):
        x=points(pr,int(j))
        y=3*x+1-int(j)
        h=pr[y[(y>=0)&(y<N)]].sum()
        f=np.abs(rfft(np.bincount(x,minlength=N)))**3
        ref=np.r_[f[:-1],f[-1:0:-1]]@c
        assert M==len(x) and h==H and abs(Q/ref-1)<.00005,(j,h,H,Q,ref)
    print('reference ok',flush=True)
    if full:
        start=time.perf_counter()
        tab=np.empty((S,3),np.uint64)
        for j in range(0,S,bs):
            tab[j:j+bs]=run.run(np.arange(S+j,S+j+bs),m[j:j+bs])
            if (j+bs)%65536==0:
                t=j+bs
                u=tab[:t,1]/tab[:t,0].astype(float)**3/N/512
                v=tab[:t,2]/tab[:t,0]
                print(t,'time',round(time.perf_counter()-start,1),'max x 1e6',
                      round(1e6*u.max(),8),N+int(u.argmax())*2,'hits',round(v.max(),6),N+int(v.argmax())*2,flush=True)
        if save:np.save(save,tab)
        for line in tab:
            m0,total,hits=map(int,line)
            assert 10**9*total<=7420*512*N*m0**3
            assert 1000*hits<=245*m0
        print('PASS: weighted proxy <= 7.420e-6, prime fraction <= .245, Z <= .1035')
    run.stop()
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('rowfile')
    p.add_argument('--full',action='store_true')
    p.add_argument('--save')
    args=p.parse_args()
    check(args.rowfile,args.full,args.save)
