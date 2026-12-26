"""Check the endpoint list of residue 1 in rows with 3 dividing the target."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import SmallRows as a
import numpy as np,time
n=1<<19;N=1<<20
from SmallInputs import MOM, config

def plus(m,c):
    src=a.tilt.source
    def half(tw,n):
        return src(tw,n).replace(b'X[tid]=make_int2(q<<sh,0);',b'if (i%3!=0) q=0; X[tid]=make_int2(q<<sh,0);')
    a.tilt.source=half
    pr=a.ge.primebits(n);pr[1]=0
    run=a.tilt.Tilt(pr,c,32)
    rows=np.arange((n//2+2)//3*3,n,3)
    tab=np.empty((len(rows),5),np.uint64)
    for j in range(0,len(rows),32):
        inds=rows[j:j+32]
        got=run.run(inds,m[j:j+32],True)
        tab[j:j+32]=got
        if j%8192==0:
            x=a.points(pr,int(inds[0]))
            x=x[x%3==0]
            f=abs(a.rfft(np.bincount(x,minlength=N)))**3
            f=np.r_[f[:-1],f[-1:0:-1]]
            assert abs(got[0,1]/(f@c)-1)<.00005
            assert abs(got[0,3]/f.sum()-1)<.00005 and abs(got[0,4]/f[::2].sum()-1)<.00005
    run.stop()
    a.tilt.source=src
    return tab,c.max()

def energyplus():
    src=a.ge.source
    def half(N,b):
        return src(N,b).replace(b'if constexpr (NN==4*BOUND)y=value*x;',b'if ((tid%NN)%3==(js[row]-1)%3)y=value*x;').replace(b'NN==4*BOUND && ac>bound',b'(tid%NN)%3==(js[row]-1)%3 && ac>bound').replace(b'7690000',b'8444000').replace(b'L(134)',b'L(137)')
    a.ge.source=half
    pr=a.ge.primebits(n);pr[1]=0
    run=a.ge.Run(N,n//4,64,pr)
    rows=np.arange((n//2+2)//3*3,n,3)
    tab=np.empty((len(rows),5),np.uint64)
    for j in range(0,len(rows),64):
        inds=rows[j:j+64]
        got=np.stack(run.run(inds),axis=1)
        tab[j:j+64]=got
        if j%8192==0:
            x=a.points(pr,int(inds[0]))
            x=x[x%3==0]
            c=np.rint(a.irfft(abs(a.rfft(np.bincount(x,minlength=N)))**2)).astype(np.int64)
            m=len(x)
            assert got[0,0]==m*2 and got[0,3]==8*int((c*c)@c)
            assert int(got[0,1])==6*int(c@c)
            c[0]=0
            assert int(got[0,4])==4*int(np.maximum(0,4222000*c-137*m*m).sum())
    run.stop()
    a.ge.source=src
    return tab

def check(tab,mom,cmax):
    assert tab.shape==mom.shape==(87381,5)
    M,E,D,T,R,pi,peak=config(19)
    assert cmax<=MOM[19][2]
    # The whole row has twice the size; sum-energy is 6 times that
    # of one sign. The restricted cubic sum is 8 times its difference moment.
    for full,half in zip(tab,mom):
        count,e,p,u,v=map(int,full)
        m,w,_,t,b=map(int,half)
        assert count==2*m and M<=m and count<20000
        assert 10**6*e*E.denominator<=6*E.numerator*m**4
        assert 10**12*u*D.denominator**2<=8*D.numerator**2*m**6
        assert 10**6*p*peak.denominator<=2*peak.numerator*m*m
        assert v<=4*131*m*m
        assert 10**8*w<=1518*512*N*m**3
        assert 10**8*max(t,2*b)<=1811*N*m**3
    print("PASS",len(tab),"half rows",int(cmax))
def verify_half(c):
    # Called immediately after the whole rows using the very same coefficients.
    tab=energyplus()
    mom,cmax=plus(tab[:,0]//2,c)
    check(tab,mom,cmax)
