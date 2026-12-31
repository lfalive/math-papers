"""Additional band-16 profiles. The final checks use exact fractions."""
from math import comb
from pathlib import Path
import json
import sys

from CheckTen import Q,M,BUDGET,bounds
from Residues import inputs,profile_constraints
from Layers import system
from Check import check

HERE=Path(__file__).resolve().parent
CASES=((9,1,1),(8,0,3),(9,3,0),(8,2,2),(7,1,4),
       (7,6,0),(6,6,1),(6,5,2),(5,5,3),(0,0,13))


def gains(p):
    n=sum(p)
    assert 0<=p[1]<=p[0]<=10 and p[2]>=0
    loss=max(2*max(0,p[0]-1),p[0]+p[1] if p[2] else 0)
    alpha=Q(M-loss,M)
    # Every padded entry costs at least .115 - 1/m > .113.
    assert Q(115,1000)-Q(1,M)>Q(113,1000)
    old_pair=inputs(16,p,True)
    gains=[Q(0)]*8
    for i,a in enumerate(p[:2]):
        if a<2:continue
        new=Q(BUDGET[a-2]-113*(10-a),1000)/alpha**2
        assert new>0
        gains[0]+=Q(comb(a,2),comb(n,2))*max(0,old_pair(i,i,a-1)-new)
    prev=inputs(16,(10,0,0))
    new=bounds()
    for j,o,r in ((1,3,3),(4,3,5),(5,3,4),(7,4,5)):
        fraction=Q(comb(p[0],o)+comb(p[1],o),comb(n,o))
        gains[j]=fraction*(prev[j]-new[j])*(Q(M-18,M)/alpha)**r
        assert gains[j]>=0
    return gains


def program(p):
    n=sum(p)
    old=inputs(16,p)
    avg1,avg2,avg3,Z,J,U,L,H=(u-v for u,v in zip(old,gains(p)))
    q,e=old[-2:]
    def gram(d):
        assert 0<d<n
        return old[d+7]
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
                  profile_constraints(16,p,old))


def main(generate=False):
    dest=HERE/'More16.json'
    if generate:
        from Find import search
        certs=[search(program(p),sum(p))[1] for p in CASES]
    else:
        certs=json.loads(dest.read_text('ascii'))
    assert len(certs)==len(CASES)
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
