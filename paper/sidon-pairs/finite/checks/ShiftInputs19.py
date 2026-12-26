"""Check the moment inputs for ShiftFour19 on all nonzero targets >= 3N/2."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
import SmallRows as small
from OrientRows import low
from Cosine19 import A,B,verify_weight
N=1<<19

def check(path):
    p=small.ge.primebits(N);p[1]=0
    original=small.tilt.weights
    old=small.points
    def cert(w):
        verify_weight(w)
        return original(w)
    small.tilt.weights=cert
    small.points=low
    try:c=small.suggest(p)
    finally:
        small.tilt.weights=original
        small.points=old
    assert int(c.max())<=1870
    assert 3*F('.068')**2*F('3.1')*1870/512<=F('.16')
    ar=np.arange(N//2,N)
    ix=(ar>=3*N//4)&(ar%3!=0)
    row=np.load(path/'row19.npy')[ix]
    full=np.load(path/'moment19.npy')[ix]
    par=np.load(path/'parity19.npy')[ix].sum(1)
    op=np.load(path/'orient19.npy')
    diff=np.load(path/'orientdiff19.npy')
    assert len(row)==len(op)==len(diff)==len(full)==len(par)==87381
    peak=off=0
    lam=(2/A+1/B)/6000
    for (m,e,g,h,_),(m2,r,*_),(m3,t),(b,w,*_),(z,_) in zip(*[q.tolist() for q in (row,full,par,op,diff)]):
        assert m==m2==m3==2*b and m>=4222
        assert e*10**9<=7392*m**4 and h*10**13<=915*m**6
        assert 4*t*10**14<=5295*m**6 and 9150<=2*5295
        assert 10**8*r<=1423*512*2*N*m**3
        assert z%8==0
        val=-(-10**15*(z//8-b**3)//b**6)
        off=max(off,val)
        assert val<=512000
        k=F(10**6,b)
        top=F(2*10**6*g,m*m)
        assert 0<=top<k<=474 and top<=89
        u=(k-top)**3
        loss=lam*F(isqrt(10**12*u.numerator//u.denominator),10**6)
        q=F(w*10**6,512*2*N*b**3)+F('.16')-loss
        peak=max(peak,-(-q*10**6//1))
    print('rows',len(row),'off-center x 1000',off,'R x 10^6',peak)
    assert peak<=30*10**6

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check(Path(sys.argv[1]))
