"""Exact check of the strengthened overlap estimate. Run without -O."""

from VerifySparse15 import rule,H,check_other,rows
from ShortAudit import alpha, b, F, p, r, N,S,pressure, polynomial, conditional,mixed
from functools import cache
from collections import defaultdict
from itertools import combinations
from TriangleAudit import covariances

if not __debug__:
    raise RuntimeError("Run without -O")
degrees=range(3,18)
credits=(78009,211128,345825,443310,484468,489874,488001,452817,
         418922,354725,314825,260095,204634,150701,81275)
charges=(839507,938639,895821,797717,696179,595301,484337,397718,
         310318,255649,185905,112493,54652,9192,0)
W={d:F(x,10**7) for d,x in zip(degrees,credits,strict=True)}
u={d:F(x,10**8) for d,x in zip(degrees,charges,strict=True)}
fee=F(352,1000)
L={d:F(mixed(d-1,0)-mixed(d-1,1),S*N**d)-W[d]/r for d in W}
T={d:pressure(d,0)+W[d]/r for d in W}

def transfer(d,h):
    if h==0: return F()
    eligible = [j for j in degrees if L[j]+(h-1)*min(L.values())<=T[d] and L[d]<=T[j]]
    if not eligible:
        return None
    # For all s >= 0 the expression below bounds the total charge
    # leaving d from below. Try zero and the crossings of any two lines.
    slopes = {F()}
    for i,j in combinations(eligible,2):
        if L[i]!=L[j]:
            s = (u[i]-u[j])/(L[i]-L[j])
            if s>0:
                slopes.add(s)
    return max(h*(u[d]-max(u[j]-s*L[j] for j in eligible))-s*T[d] for s in slopes)



@cache
def joint(d,h,cap,a,c):
    l=d-h
    # T pairs of active and direct, S pairs of active and active
    den=N*cap.denominator
    u=int((p+p*cap)*den)
    v=int((p-r*cap)*den)
    pair = [(0,0,143*(den-u)), (0,1,143*u), (1,1,57*(den-v)), (1,2,57*v)]
    extra=round(cap**2*den**2*p*r)
    assert extra==cap**2*den**2*p*r
    x=int(den*r);y=int(den*p)
    square=[(0,0,x*x+extra),(0,1,2*x*y-2*extra),(0,2,y*y+extra)]
    free=lambda use:[(0,0,143),(use,1,57)]
    factors=[pair]*a+[square]*c+[free(0)]*(h-a-2*c)+[free(1)]*(l-a)
    dist={(0,0):1}
    for factor in factors:
        nxt=defaultdict(int)
        for (j,k),z in dist.items():
            for o,t,w in factor:nxt[j+o,k+t]+=z*w
        dist=nxt
    total=N**(d-a-2*c)*den**(a+2*c)
    assert sum(dist.values())==total
    z=rule(d,l)
    bill=sum(t*(b[0][k]+z[j]*(b[1][k]-b[0][k])) for (j,k),t in dist.items())
    return F(mixed(d,0),S*N**(d+1))-bill/(S*total)
def markedx(d,h):
    y=d-h
    z=rule(d,y)
    P=polynomial(y)
    bill=0
    slope=S
    for k,w in enumerate(P):
        score=lambda m:(1-z[k])*b[0][min(m,23)]+z[k]*b[1][min(m,23)]
        j=max(k,1)
        slope=min(slope,(score(j)-score(j+h))/h)
        bill+=w*(score(k)-h*p*slope+(k==0)*slope)
    return bill/(S*N**y) - F(mixed(d,0),S*N**(d+1))
@cache
def dis(i,c,l,h):
    # slope h-weighted
    a=conditional(i,l,c)
    e=conditional(i,l,c+h)
    z=143**l if c==0 else 0
    f=b[i][1]-b[i][1+h]
    g=a-e-z*(b[i][0]-b[i][h]-f)
    return a*h+z*f,g
@cache
def marked_y(d,c,h):
    n=d-c
    l=n-h
    a,g=dis(0,c,l,h)
    z,k=dis(1,c,l,h)
    base=(r*a+p*z-p*h*(r*g+p*k))/(h*S*N**l)-F(mixed(n,c),S*N**(n+1))
    slope=p*r*(k-g)/(h*S*N**l)
    return base,slope

def active():
    assert min(L[d] for d in range(3,12))>=F(85,1000)
    assert min(L.values())>=F(55,1000)
    for d in W:
        for n in range(d+1):
            rule(d,n)
    count=0
    highest=F()
    for d in W:
        for h in range(d+1):
            dev=transfer(d,h)
            if dev is None:continue
            if h:
                highest=max(highest,markedx(d,h)+W[d]-dev)
                assert highest < fee
            cap=max((H[j] for j in W if L[d]<=T[j] and L[j]+(h-1)*min(L.values())<=T[d]),default=0)
            for a in range(min(h,d-h)+1):
                for c in range((h-a)//2+1):
                    slack=joint(d,h,cap,a,c)+dev-W[d]
                    assert slack>=0,(d,h,a,c,float(slack))
                    count+=1
    assert count==1026
    print(count,'active configurations. Marked excess',float(highest))
    adjusted=[p*alpha+F(mixed(d,0),S*N**(d+1))-W.get(d,0) for d in range(3,55)]
    assert all(x>=y>0 for x,y in zip(adjusted,adjusted[1:]))
    total=sum(adjusted)+52*F(14,10**6)
    print('Degree total with allowance',float(total))
    assert total < F(1499295,10**5)
    assert F(1499295,10**5)+fee/50<15


def conditional_squares():
    assert pressure(19,0)<11*F(55,1000)
    assert pressure(18,0)<F(563,1000)
    low=p-r*H[17]
    assert low>0 and p+p*H[17]<F(1,2)
    pair=2*low*(1-low)-2*(p/r)*H[17]**2
    for t in range(5):
        assert t*pair+(9-2*t)*low/(1-low) > p/r


def marked():
    count=0
    worst=F()
    for d in range(3,96):
        for c in range(int(d<=17),min(23,d+1)):
            U=pressure(d,c)
            for h in range(1,min(11,d-c)+1):
                u=min(h,int((1000*U-55*h)//30))
                if u<0:continue
                v=h-u
                initial,slope=marked_y(d,c,h)
                amount=initial+max(0,slope)*(u*H[3]+v*H[17])
                assert amount < fee
                worst=max(amount,worst)
                count+=1
    assert count==19828
    print(count,'marked configurations. Worst excess',float(worst))


if __name__=='__main__':
    active()
    conditional_squares()
    covariances()
    marked()
    I,raw=rows()
    check_other(I,raw)
    gap=max(a-b for row in raw for a,b in zip(row,row[1:]))
    assert p*r*max(H.values())*gap<=F(3634,10**5)*S
    assert F(1499295,10**5)+F(97,500)*F(3634,10**5)<15
    print('All arithmetic checks passed.')
