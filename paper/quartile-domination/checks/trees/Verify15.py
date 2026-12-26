"""Consequences of the dependent sampling bound for degrees 14 and 15."""
from fractions import Fraction as F
from math import comb
from Verify16 import K, SCALE, polynomial, multiply, rows
from VerifyPairs16 import p, r, W, binomial

if not __debug__:
    raise RuntimeError("Run without -O")


def prices(I,B):
    mix = [r*x+p*y for x,y in zip(*B)]
    C = []
    for d in range(3,64):
        z = sum(x*mix[min(k,K)] for k,x in enumerate(binomial(d,p)))
        C.append((p*(SCALE-I)+z)/SCALE-W.get(d,0))
    assert min(C)>0 and all(a>=b for a,b in zip(C,C[1:]))
    for q,s in ((14,F(4467,100)),(15,F(5033,100)),(17,F(60))):
        index = int(s)
        A = C[index]
        B0 = sum(C[:index])-index*A + F(22532,10**6)
        assert B0 + A*s < q
        print("q", q, "A", float(A), "B", float(B0))
        if q==14:
            assert 3*A < 1 and 48*A+B0 > 14
            for m,t in ((2,2),(3,1),(4,0)):
                # m*(48A+B-14)/(m-1-3A) is decreasing.
                assert m*(48*A+B0-q) < (t+1)*(m-1-3*A)
        if q==15:
            assert 3*A < 1 and 52*A+B0 > 15
            assert 3*(52*A+B0-q) < 3-1-3*A
            assert 2*(52*A+B0-q) < 2*(2-1-3*A)
            assert 106*A + 2*B0 + 1 < 32
        if q==17:
            assert 60*A+B0 < F(16702,1000)
            assert 1+3*A < F(1528,1000)


def single_root(I,B):
    # q=15, m=2, a=1, n=108. Plans (root, neighbours, others, weight).
    n = 108
    plans = [(0,2,28,7),(1,0,30,8)]
    total = sum(w for x,y,u,w in plans)
    fixed = sum(w*((x+y+u)*(SCALE-I)+B[x][y]) for x,y,u,w in plans)
    charges = []
    for d in range(1,59):
        largest = 0
        for i in (0,1):
            for h in range(min(3-i,d-i)+1):
                cost = 0
                for x,y,u,w in plans:
                    bill = 0
                    for state in (0,1):
                        v = polynomial(3,y,h,state if i else -1)
                        z = polynomial(n-4,u,d-i-h,-1 if i else state)
                        bill += sum(t*B[state][min(K,j+x*i)]
                                    for j,t in enumerate(multiply(v,z)))
                    count = comb(3,y)*comb(n-4,u)
                    cost += w*((bill+count-1)//count)
                largest = max(largest,cost)
        charges.append(largest)
    # One low vertex, one further degree-three vertex and two slots per
    # degree 4..57. Vertices of degree >=58 can ignore all but 58 neighbours.
    high = [charges[2]]
    for value in charges[3:-1]:
        high.extend([value]*2)
    high.extend([charges[-1]]*106)
    bill = fixed + max(charges[:2]) + sum(sorted(high,reverse=True)[:106])
    print("q=15  n=108  m=2  a=1  bound",float(F(bill,total*SCALE)))
    assert 1000*bill < 31924*total*SCALE


if __name__ == "__main__":
    I, B = rows()
    prices(I,B)
    single_root(I,B)
    print("All arithmetic checks passed.")
