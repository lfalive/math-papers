"""Separated upper intervals in bands 16 to 18. See Upper.md."""
from math import comb
from SmallInputs import config,offdiag
from Whole import cube,CERT
from Pad19 import F,step,P,sqrt
# Minimum length, E, D^2, D^2 without zero, R, unshifted R, T and G
BOUNDS={16:(357,168,54344,34500,290,329,378,629),
        17:(639,82,11700,8500,135,150,177,339),
        18:(1164,40,2618,2061,65,71,84,174)}
SHORT16=(368,165,51867,33688,280,315,369,587)
SIZE={16:9,17:11,18:14}
# Maximum first and second moments in thousandths for the shorter intervals
JOINT={16:(1563,3096),17:(1900,4500),18:(2100,5500)}

def check(k,short=False,trace=False):
    l=SIZE[k]+int(short)
    low,e,d,d0,r,r0,t,g=SHORT16 if k==16 and short else BOUNDS[k]
    m=config(k)[0]
    _,_,gam,beta,_=CERT[k]
    b=F(beta,1000);y=F(gam,1000)
    K=F(10**6,low)
    z=d0+(K*g+g*g)*K/10**6
    assert K>8*r and r<=r0 and g*t<K*e and z<d
    d2=(8*d+28*z)/36
    U=((4*r+2*r0)*K+10*cube((K*g)**2*d))/16-r**2
    J=6*cube((K*d/16)**2)
    H=(2*K*e+7*g*t)/27+2*sqrt(d*K*t)/3
    x=offdiag(k,l-1)
    par=(1,m,F(e)*3/8,sqrt(d2)*3/8,K,F(r,4),0,(x+offdiag(k,l))/2,H*9/64,J/16)
    w=[F(1)]
    for a in range(l):
        if not a:cost=1
        else:
            if short:bd,second=(F(v,1000) for v in JOINT[k])
            else:
                bd=sqrt((y+(1-y)/a)*((l-1)*b+x))+b/2
                second=None
            cost=step(w,a,10000,par,bd,U/16,ordinary_second=second)[0]
        assert 0<cost<P,(k,l,a,cost)
        w.append(F(w[-1]*(P-cost)//1,P))
        if trace:print(a+1,cost,int(w[-1]*P))
        assert w[-1]>0
    return int(w[-1]*P)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for k in BOUNDS:
        for short in (False,True):
            print(k,SIZE[k]+int(short),check(k,short),flush=True)
