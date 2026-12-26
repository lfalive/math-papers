"""Verify the reduction of the low-degree table to the finite sample lists."""
from fractions import Fraction as F
from math import comb
from VerifyFewRoots import rows, fixed, SCALE, K

if not __debug__:
    raise RuntimeError("Run without -O")

rates=(538,484,444,410,384,362,344,328,314,302,292)
exceptions=[
    (5,3,2),(8,3,3),(8,5,2),(9,5,2),(12,2,4),
    (12,3,2),(13,2,3),(13,15,1),(13,16,1),(14,2,2)]
samples=[(5,m,1,t) for m,t in enumerate([52,59,65],8)]
samples.extend((q,3,3,t) for q,t in [(6,25),(7,28),(9,33),(10,36)])
for q,sizes in enumerate(([32,40,48,55],[45,54,63],[60,70],[65,76],
                         [59,70,82],[50,62,75,87],[53,66,79,92]),6):
    samples.extend((q,m,2,t) for m,t in enumerate(sizes,8-len(sizes)))
samples += [(13,3,2,42)] + [(13,m,1,14*m-3) for m in range(17,24)]
samples += [(13,2,4,29)]
limits={
    5:(4,1,1,1),6:(4,2,1,1),7:(4,2,2,1),8:(4,2,2,1),9:(4,2,2,1),10:(4,2,2,1),
    11:(4,2,1,1),12:(3,1,1,1),13:(2,1,1,1),14:(1,1,0,0),15:(0,0,0,0)}

def bound(q,m):
    if (q==5 and m>=8) or (q==13 and m>=15): return 0
    return limits[q][min(m-2,3)]


def table():
    I,B=rows()
    assert len(samples)==38
    for q,m,a,t in samples:
        U=4*(q-2)*m+3*a
        assert fixed(I,B,U,m,t)<q*m+(m-1)*a
    covered={(q,m,a) for q,m,a,t in samples} | set(exceptions)
    left=set()
    for q,rate in enumerate(rates,5):
        p=F(rate,1000)
        r=1-p
        def cost(d):
            return (p*(SCALE-I)+sum(comb(d,k)*p**k*r**(d-k)*
                (r*B[0][min(k,K)]+p*B[1][min(k,K)]) for k in range(d+1)))/SCALE
        start=4*(q-2)+3
        surplus=sum(cost(d) for d in range(3,start))-q
        slope=1+3*cost(start)
        assert surplus>0 and 0<slope<3
        for m in range(2,25):
            top=2*m
            if m>slope:
                top=min(top,int(m*surplus//(m-slope)))
            # Corollary on the low vertices precedes this table.
            if q==14: top=min(top,2 if m==2 else int(m==3))
            if q==15: top=0
            if m==24:
                assert top<=bound(q,m)
            for a in range(bound(q,m)+1,top+1):
                if (q,m,a) not in covered: left.add((q,m,a))
    assert not left,sorted(left)
    print("All low-degree table reductions passed.")


if __name__=="__main__":
    table()
