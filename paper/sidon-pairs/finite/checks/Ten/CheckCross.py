"""Extra profiles from mixed ranks and the remaining 2x+y convolutions."""
from pathlib import Path
from math import comb
import json
import sys
from CheckTen import Q,BUDGET,M,E,D,G,T,root
from CheckProfiles import gains
from Residues import inputs,profile_constraints,supports,directions,signs
from Layers import system
from Check import check

HERE=Path(__file__).resolve().parent
OPPOSITE=(147,439,624,825,1007,1192,1354,1516,1677,1848,2010,2172)
ONE=(214,315,427,522,626,710,797,883,968,1058,1148,1235)
BOTH=(248,366,449,542,625,718,798,882,965,1048,1125,1202)
R=106
V=2284
CASES=(
    (9, 0, 2),(8, 1, 3),(7, 0, 5),(8, 5, 0),(7, 5, 1),
    (7, 4, 2),(7, 3, 3),(6, 4, 3),(6, 3, 4),(6, 2, 5),
    (6, 1, 6),(5, 4, 4),(5, 3, 5),(5, 2, 6),(5, 1, 7),
    (5, 0, 8),(4, 4, 5),(4, 3, 6),(4, 2, 7),(4, 1, 8),
    (4, 0, 9),(3, 3, 7),(3, 2, 8),(3, 1, 9),(3, 0, 10),
    (2, 2, 9),(2, 1, 10),(2, 0, 11),(1, 1, 11),(1, 0, 12),
)


def data(p):
    n=sum(p)
    assert n<=13 and 0<=p[1]<=p[0]<=10 and 0<=p[2]
    alpha=Q(M-max(2*max(0,p[0]-1),p[0]+p[1] if p[2] else 0),M)
    K=Q(10**6,M)
    old=inputs(16,p)
    v=old[:]
    v[:8]=[x-y for x,y in zip(old,gains(p))]
    pair=inputs(16,p,True)
    # The mean already accounts for pure pairs in a common colour.
    # The maximum over single pairs also caps every incoming average.
    cap=Q(0)
    for i in range(3):
        for j in range(i,3):
            a,b=p[i],p[j]-int(i==j)
            if not a or not b:continue
            if i==j!=2:
                fee=BUDGET[0]-113*(10-a)
            elif i==j:
                fee=BOTH[n-2]
            elif j==2:
                fee=ONE[a+p[2]-2]
            else:
                fee=OPPOSITE[p[2]]
            fee=Q(fee,1000)/alpha**2
            cap=max(cap,fee)
            if i==j!=2:continue
            prev=min(pair(i,j,b),pair(j,i,a-int(i==j)))
            w=Q((1 if i==j else 2)*a*b,n*(n-1))
            v[0]-=w*max(0,prev-fee)
    for d in range(1,n):
        v[7+d]=min(v[7+d],cap)
    # Three rows with more than one endpoint colour.
    q=Q(106)
    J=(D*root(K*R)+2*(85*R+V))/3
    for w,l in supports(p,3):
        if l[0]==l[2]!=2:continue
        f=directions(l)
        q=max(q,f*R)
        v[1]-=w*f*(T-R)/alpha**3
        v[4]-=w*f*f*(D*root(K*T)-J)/alpha**5
        v[5]-=w*f*f*K*(T-R)/alpha**4
    v[-2]=min(v[-2],q/alpha**3)
    # The changed-sign case alone uses a doubled variable.
    for w,l in supports(p,4):
        if l[0]==l[3]!=2:continue
        f=directions(l)
        _,_,same,opp=signs(l)
        count=(48*f)**2-same-opp
        assert count>=0
        v[7]-=w*count*D*(root(K*T)-root(K*R))/(48**2*alpha**5)
    assert all(0<x<=y for x,y in zip(v,old))
    return v


def program(p):
    n=sum(p)
    v=data(p)
    avg1,avg2,avg3,Z,J,U,L,H=v[:8]
    q,e=v[-2:]
    def gram(d):
        assert 0<d<n
        return v[d+7]
    def conditions(s,z,mu):
        z0,z1=z[1]
        s.ge(avg1-mu[1],gram(1)*mu[1]-z0,Z-z0-z1)
        z0,z1,z2=z[2]
        s.ge(avg2-mu[2],q*mu[2]-z0,J-z0-z1,U-z0-2*z1-z2)
        z0,z1,z2,z3=z[3]
        s.ge(avg3-mu[3],e*mu[3]-z0,L-z0-2*z1-z2,H-z0-3*z1-3*z2-z3)
    scales=(0,5,280,120)
    units=(0,Q(4,M),Q(48,10**6),Q(48,10**6))
    assert max(gram(n-1),q/16,e/16)<=20
    assert Z<=5*scales[1]**2 and U<=5*scales[2]**2 and H<=5*scales[3]**2
    return system(n,scales,units,(1,16,16),gram,q,e,conditions,
                  profile_constraints(16,p,inputs(16,p)))


def main(generate=False):
    dest=HERE/'Cross16.json'
    if generate:
        from Find import search
        certs=[search(program(p),sum(p))[1] for p in CASES]
    else:
        certs=json.loads(dest.read_text('ascii'))
    assert len(certs)==len(CASES)>0
    for p,cert in zip(CASES,certs):
        assert all(type(v) is int for v in cert)
        v=check(program(p),cert)
        print(p,v*10**9//1)
        assert v>=Q(1,10000)
    if generate:
        with dest.open('x',encoding='ascii',newline='\n') as f:
            f.write(json.dumps(certs,separators=(',',':'))+'\n')


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    main('--search' in sys.argv)
