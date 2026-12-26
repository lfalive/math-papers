from pathlib import Path
import sys, time, math, argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
import GoldEnergy as ge
import Tilt20 as tilt
from SmallInputs import config, MOM, EXCESS, F
import numpy as np
from scipy.fft import rfft,irfft
N=1<<20
def energy(k,file):
    n=1<<k
    b=n//4
    # Zero pad up to length 2^20. Every sum is strictly below N.
    src=ge.source
    ge.source=lambda n0,b0:src(n0,b0).replace(b'NN==4*BOUND',b'true').replace(b'7690000',str((1000*EXCESS[k][0])).encode()).replace(b'L(134)',('L(%d)'%EXCESS[k][1]).encode())
    pr=ge.primebits(n);pr[1]=0
    r=ge.Run(N,b,64,pr)
    ge.source=src
    a=np.empty((n//2,5),np.uint64)
    for j in range(n//2,n,64):
        v=np.stack(r.run(np.arange(j,j+64)),axis=1)
        a[j-n//2:j-n//2+64]=v
        if j%(n//16)==0:
            x=np.flatnonzero(pr[:b]&pr[j-1:j-1-b:-1])
            w=np.bincount(np.r_[x,j-1-x],minlength=N)
            c=np.rint(irfft(rfft(w)**2)).astype(np.int64)
            m=int(w.sum())
            val=[m,c@c,0,(c*c)@c,0]
            c[j-1]=0;val[2]=c.max()
            val[4]=np.maximum(0,(1000*EXCESS[k][0])*c-EXCESS[k][1]*m*m).sum()
            assert list(v[0])==val,(val,v[0])
            print('energy',2*j,round(time.perf_counter()-start,2),flush=True)
    r.stop()
    assert a[:,0].max()<20000
    if file is not None:np.save(file,a)
    return a
def points(pr,j):
    b=len(pr)//4
    l=np.flatnonzero(pr[:b]&pr[j-1:j-1-b:-1])
    return np.r_[l,j-1-l]
def suggest(pr):
    # Seed selection affects the upper bound only through integer weight tests.
    n=len(pr)
    t=np.zeros(N)
    sample=[(0,12),(2,8),(4,4),(14,4),(22,3),(52,3),(58,4),(80,4),(184,4),(290,4)]
    sample+=[(n*i//16,3)for i in range(1,17)]
    if n==1<<19:sample+=[(t-n,12)for t in (524674,525922,526784,525092,974384,792406)]
    for a,h in sample:
        x=points(pr,(n+a)//2)
        f=(abs(rfft(np.bincount(x,minlength=N)))/len(x))**3
        t+=h*np.r_[f[:-1],f[-1:0:-1]]
    t+=.00015
    w=np.clip(np.rint(512*np.cbrt(np.tile(t[::2],2)/t)),238,1460).astype(np.int64)
    return tilt.weights(w)
def cubic(k,m,c):
    n=1<<k
    pr=ge.primebits(n);pr[1]=0
    print('k',k,'c max',c.max(),flush=True)
    run=tilt.Tilt(pr,c,32)
    tab=np.empty((n//2,5),np.uint64)
    for j in range(n//2,n,32):
        result=run.run(np.arange(j,j+32),m[j-n//2:j-n//2+32],True)
        tab[j-n//2:j-n//2+32]=result
        if j%(n//16)==0:
            for h in [0,3]:
                x=points(pr,j+h)
                f=abs(rfft(np.bincount(x,minlength=N)))**3
                f=np.r_[f[:-1],f[-1:0:-1]]
                y=3*x+1-j-h
                hits=pr[y[(y>=0)&(y<n)]].sum()
                a,q,t,u,v=result[h]
                assert len(x)==a and t==hits and abs(q/(f@c)-1)<.00005
                assert max(abs(u/f.sum()-1),abs(v/f[::2].sum()-1))<.00005
            print('cubic',2*j,round(time.perf_counter()-start,2),flush=True)
    run.stop()
    return tab,c.max()
def certify(k,a,tab,cmax):
    n=1<<k
    assert a.shape==tab.shape==(n//2,5) and np.array_equal(a[:,0],tab[:,0])
    M,E,D,T,R,pi,peak=config(k)
    norm,cut,X=EXCESS[k]
    t,r,limit=MOM[k]
    t,r=F(t),F(r)
    assert 0<cmax<=limit
    # All comparisons below are over Python integers.
    for y,z in zip(a,tab):
        m,e,h,u,v=map(int,y)
        _,w,q,b,g=map(int,z)
        assert M<=m<20000
        assert 10**6*e*E.denominator<=E.numerator*m**4
        assert 10**12*u*D.denominator**2<=D.numerator**2*m**6
        assert 10**6*h*peak.denominator<=peak.numerator*m*m
        assert v<=X*m*m and q*pi.denominator<=m*pi.numerator
        assert 10**6*w*r.denominator<=r.numerator*512*N*m**3
        assert 10**6*max(b,2*g)*t.denominator<=t.numerator*N*m**3
    # Rounded-up fourth norms (true norm plus the worst transform error).
    s,h=map(F,{19:('.056','.067'),18:('.067','.080'),17:('.080','.095'),16:('.095','.113')}[k])
    assert (s-32*F(31,10**7))**4>=E/10**6
    assert (h-32*F(44,10**7))**4>=2*E/10**6
    assert r+3*s*s*F('3.1')*limit/512<=R
    assert t+3*h*h*F('4.4')<=T
    print('PASS',k,'rows',n//2,'max weight numerator',int(cmax),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('k',type=int,choices=[16,17,18,19])
    p.add_argument('folder',type=Path,help='temporary arrays directory')
    args=p.parse_args()
    k=args.k
    args.folder.mkdir(exist_ok=True,parents=True)
    name=args.folder/('row%d.npy'%k)
    other=args.folder/('moment%d.npy'%k)
    start=time.perf_counter()
    ge.initialize()
    a=energy(k,name)
    pr=ge.primebits(1<<k);pr[1]=0
    c=suggest(pr)
    tab,cmax=cubic(k,a[:,0],c)
    np.save(other,tab)
    certify(k,a,tab,cmax)
    if k==19:
        from PaletteRows import verify_half
        verify_half(c)
