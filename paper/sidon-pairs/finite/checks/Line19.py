"""Seventeen same-residue rows in the upper score class. See Line19.md."""
c1=[2543,2506,2492,2485,2473,2468,2465,2461,2458,2454,2451,2447,2444,2442,2440,2438]
c2=[2557,2521,2507,2500,2488,2481,2478,2474,2471,2467,2464,2460,2457,2455,2453,2451]
from fractions import Fraction as F
from Blend19 import cbrtfrac
from Pad19 import step,P,clip,sqrt,D,R,T,m
def verify(c1,c2,m0=4510,e4=F('9.431'),f3=F(129),l=17,verbose=True):
    # c1, c2 are upper bounds, in 1e-3, on average pair means
    # including, respectively, none or all of the tripling terms.
    M=m0-2*(l-1)
    al=F(M,m0)
    g0=F(10**6,m0)
    g=F(10**6,M)
    p0=F('69.12')
    J=6*cbrtfrac((g0*p0/16)**2)
    U=F(2110)
    H=F(9505)/36+3*D*sqrt(g0*T)/4
    pi=F('.026')
    X=F(m0,m)*(clip(l-1)+clip(l))/2
    data=(1,M,e4,sqrt(f3),g,R/al**3,pi*F(m0,m)/al,X/al,H/al**5,J/al**5)
    w=[F(1)]
    for d in range(l):
        if d:
            A=F(c1[d-1],1000)*F(m0,m)/al
            B=F(c2[d-1],1000)*F(m0,m)/al
            val,its=step(w,d,5000,data,A,U/al**4,B)
        else:val=1
        if verbose and d>=13: print(d+1,w[-1]*P,val)
        w.append(F(w[-1]*(P-val)//1,P))
        assert w[-1]>0
    if verbose:print('bound',l,int(w[-1]*P))
    return w[-1],w[-2]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    assert verify(c1,c2)[0]>=F(149781,P)
