"""Independent arithmetic for the short-cycle sampling bound.

The fee table is derived by Verify16.rows. The two subsequent calculations
use conditioning on the total number selected, and binomial products.
Run with Python 3.10+, standard library only, without -O.
"""
from fractions import Fraction as F
from functools import cache
from math import comb
from Verify16 import rows

if not __debug__:
    raise SystemExit("Run without -O.")

S = 10**10
P, R, N = 57, 143, 200
p, r = F(P,N), F(R,N)
W = (0,0,0,179,309,425,482,495,507,487,453,438,392,343,288,239,157,81)
LAMBDA = (0,0,0,69,99,125,131,121,126,117,92,98,79,70,56,45,30,22)
eligible = range(3,18)
I, b = rows()
assert all(len(row)==24 for row in b)
assert all(a >= c >= 0 for a,c in zip(*b))
assert all(all(x>=y for x,y in zip(row,row[1:])) for row in b)
alpha = 1-F(I,S)
assert alpha < F(660,1000)


@cache
def polynomial(n, a=P, den=N):
    """Coefficients of (den-a + a z)^n."""
    return tuple(comb(n,i)*(den-a)**(n-i)*a**i for i in range(n+1))


@cache
def conditional(i, n, c):
    """Charge times S*N^n for c fixed and n binomial neighbours."""
    return sum(w*b[i][min(j+c,23)] for j,w in enumerate(polynomial(n)))


def mixed(n, c):
    return R*conditional(0,n,c)+P*conditional(1,n,c)


def credit(d):
    return F(W[d],10000) if d in eligible else F()


def pressure(d, c):
    n = d-c
    return alpha-F(conditional(0,n,c)-conditional(1,n,c), S*N**n)


def net(d):
    return p*alpha + F(mixed(d,0), S*N**(d+1)) - credit(d)


def influence(d):
    return p/r if d<=13 else F(304,1000)


@cache
def choice(d, l):
    """The lower p-quantile and its covariance with any one input."""
    start = 0
    probs = polynomial(l)
    z = []
    for weight in probs:
        share = max(F(), min(F(1), (p*N**l-start)/weight))
        z.append(share)
        start += weight
    assert sum(a*w for a,w in zip(z,probs)) == p*N**l
    if l:
        moment = sum(j*a*w for j,(a,w) in enumerate(zip(z,probs))) / (l*N**l)
        gap = (p**2-moment)/(p*r)
        assert gap >= 0
        if gap > influence(d):
            z = [p + influence(d)*(a-p)/gap for a in z]
    return tuple(z)


def gain(d, l):
    z = choice(d,l)
    saving = F()
    for a in range(d+1):
        # Given a successes, their positions form a uniform a-subset.
        prob = sum(z[j]*comb(l,j)*comb(d-l,a-j)
                   for j in range(max(0,a-d+l),min(l,a)+1))/comb(d,a)
        saving += polynomial(d)[a]*(prob-p)*(b[0][a]-b[1][a])
    return saving/(S*N**d)


def active():
    L = {d:F(mixed(d-1,0)-mixed(d-1,1),S*N**d)-credit(d)/r for d in eligible}
    assert min(L[d] for d in range(3,14)) >= F(69,1000)
    assert min(L.values()) >= F(55,1000)
    n = 0
    for d in eligible:
        T = pressure(d,0)+credit(d)/r
        for l in range(d+1):
            g = gain(d,l)
            for h in range(d-l+1):
                if h*min(L.values()) > T:
                    continue
                transfer = F(3,50)*(h*L[d] - min(T,h*max(L.values())))
                assert g+transfer+F(LAMBDA[d]*(d-h-l),10000) >= credit(d)
                n += 1
    assert n == 985
    print(n, "active patterns checked by conditioning on the total selected.")


@cache
def powers(i,u,v):
    """Product of the two biased binomials for status i."""
    e = polynomial(u,57 if i==0 else 0,143)
    f = polynomial(v,9291 if i==0 else 1691,25000)
    return tuple(sum(e[t]*f[k-t] for t in range(max(0,k-v),min(u,k)+1))
                 for k in range(u+v+1))


def value(i,u,v,j,c):
    return sum(w*conditional(i,j,c+a) for a,w in enumerate(powers(i,u,v)))


def others():
    count = 0
    worst = F()
    argmax = None
    by_degree = {}
    for d in range(3,80):
        bound = F()
        for c in range(int(d<=17),min(d,22)+1):
            n = d-c
            baseline = mixed(n,c)
            U = pressure(d,c)
            for u in range(min(n,11)+1):
                for v in range(min(n-u,11-u)+1):
                    if 69*u+55*v > 1000*U:
                        continue
                    j = n-u-v
                    bill = R*value(0,u,v,j,c) + P*value(1,u,v,j,c)
                    denom = 143**u * 25000**v
                    extra = F(bill*N**(u+v)-baseline*denom, S*N**(n+1)*denom)
                    if extra > worst:
                        worst, argmax = extra, (d,c,u,v)
                    bound = max(bound,extra)
                    count += 1
        by_degree[d] = bound
    tail = F(mixed(69,0),S*N**70)-F(mixed(0,23),S*N)
    assert count == 89445 and max(worst,tail) < F(8,100000)
    print(count, "other patterns checked by polynomial products.")
    print("Largest excess", float(worst), "at", argmax, "tail",float(tail))
    return by_degree,tail


if __name__ == "__main__":
    active()
    by_degree,tail = others()
    charges = [net(d) for d in range(3,55)]
    assert all(a>=b>0 for a,b in zip(charges,charges[1:]))
    assert sum(charges)+52*F(8,100000) < F(1494674,100000)
    assert 2*max(LAMBDA)==262
    # Keep the positive excess separately for each degree.
    adjusted = {d: net(d)+by_degree[d] for d in range(3,80)}
    assert all(adjusted[d]>=adjusted[d+1] for d in range(3,79))
    assert net(79)+F(8,100000) < adjusted[54]
    total = sum(adjusted[d] for d in range(3,55))
    assert total < F(149438,10000)
    assert F(149438,10000)+F(281,131)*F(262,10000) == 15
    print("Degree-specific bound", float(total), "below 14.9438")
    print("All arithmetic checks passed.")
