"""Third-order shift cancellation on nonzero residues. See Cosine19.md."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
import SmallRows as small
from Score19 import weights
N=1<<19
L=2*N
A,B=F(1196,1000),F(18,10)

def verify_weight(w,A=A,B=B):
    # Exact upper and lower intervals for inverse squares, grouped by numerator.
    hist=np.bincount(w).tolist()
    assert len(w)==L and 238<=w.min()<=w.max()<=1460
    scale=10**9
    lower=upper=second=fourth=0
    for i,h in enumerate(hist):
        if not h:continue
        q=scale*512**2//(i*i)
        lower+=h*q
        upper+=h*(q+1)
        second+=h*(q+1)**2
        fourth+=h*i**4
    a0=F(lower,L*scale)
    a1=F(upper,L*scale)
    a2=F(second,L*scale**2)
    b=F(fourth,L*512**4)
    assert A*A>a1 and 2*(A*A-a1)**2>=a2-a0**2
    assert B**2>=2*b
    print('weight bounds',a1,a2,b,flush=True)

def verify(path,rebuild):
    base=np.load(path/'row19.npy')
    tab=np.load(path/'moment19.npy')
    group=weights(path)
    p=small.ge.primebits(N);p[1]=0
    original=small.tilt.weights
    def checked(w):
        verify_weight(w)
        return original(w)
    small.tilt.weights=checked
    try:coef=small.suggest(p)
    finally:small.tilt.weights=original
    assert int(coef.max())<=1870
    if rebuild:
        import time
        small.ge.initialize()
        small.start=time.perf_counter()
        got,_=small.cubic(19,base[:,0],coef)
        assert np.array_equal(got,tab)
        print('fixed point arrays match',flush=True)
    small.certify(19,base,tab,coef.max())
    best=[(0,0)]*2
    lam=(2/A+1/B)/6000
    assert 3*F(56,1000)**2*F(31,10)*1870/512<F(11,100)
    for j,((m,_,g,_,_),(_,w,_,_,_),s) in enumerate(zip(base.tolist(),tab.tolist(),group.tolist())):
        if s<0:continue
        den=512*L*m**3
        v=F(w*10**6,den)+F(11,100)
        # K-G in millionths. Round its 3/2 power down.
        assert g<m
        u=F(10**6*(m-g),m*m)**3
        loss=lam*F(isqrt(10**12*u.numerator//u.denominator),10**6)
        bound=-(-(v-loss)*10**6//1)
        key=int(s>=17)
        best[key]=max(best[key],(bound,N+2*j))
    print('shifted upper, 10^-12',best,flush=True)
    assert best[0][0]<=13630000 and best[1][0]<=14400000

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify(Path(sys.argv[1]),'--rebuild' in sys.argv)
