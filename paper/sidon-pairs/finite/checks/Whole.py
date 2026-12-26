"""Exact all-residue recursion for the three lower bands. See Whole.md."""
from math import comb
from SmallBound import F,config,offdiag,sqrt
from Progress20 import step,a_limit,P
from Rank19 import envelope

# count, upper bounds for pi, gamma, beta (thousandths), parity P
CERT={16:(8,38,411,547,5954),17:(10,33,401,522,1376),18:(13,30,395,507,304)}

def cube(v):
    lo,hi=0,10**6
    assert 0<v<=hi**3
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3>=v:hi=mid
        else:lo=mid
    return F(hi)

def evaluate(k,plain=False):
    l,p,g,b,hp=CERT[k]
    p,g,b=(F(q,1000) for q in (p,g,b))
    m,E,D,T,R,_,G=config(k)
    K=F(10**6,m)
    if plain:hp=D**2
    assert K>8*R and hp>=D**2/2 and 0<p<F(1,2)
    H=(2*K*E+7*G*T)/36+3*D*sqrt(K*T)/4
    w=[F(1)]
    x=offdiag(k,l-1)
    X=(offdiag(k,l)+x)/2
    for d in range(l):
        z=None
        j=6*cube((K*hp/16)**2)
        U=K*R-R**2
        if d:
            z=sqrt((g+(1-g)/d)*((l-1)*b+x))+b/2
        if d>=2:
            a=F(a_limit(d,w[-1],w[-2]/w[-1]-1),P)
            j=min(j,envelope(K*hp,R,2*a/d,R))
            share=F(d//2+d-1,3*comb(d,2))
            c=cube((K*G)**2*hp)
            U=K*R/4+3*c/4+share*K*T/8-R**2
        par=(l,m,E,D,K,R,p,X,H,j)
        cost=step(w,d,10000,par,z,U)[0]
        assert 0<cost<P,(k,d,cost)
        w.append(F(w[-1]*(P-cost)//1,P))
        assert w[-1]>0
    return [int(v*P) for v in w[1:]]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for k in CERT:
        print(k,evaluate(k))
    print(18,'without parity',evaluate(18,True))
