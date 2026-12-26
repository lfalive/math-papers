"""Extension to arbitrary matchings, with an optimal choice among maximum ones."""
from fractions import Fraction
from itertools import product
from math import comb
from AnchorAudit import b, bounds, high, prices, profiles, R, slot, split, table, target, tau, unit

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

lam = Fraction(7003, 100000)
P = dict(zip(range(3,16), bounds[:13]))
for d in range(16,21):
    P[d] = Fraction(388,1000)
    assert bounds[d-3] <= P[d]
assert all(P[d] >= P[d+1] for d in range(3,20))


def single(k):
    # Twice the base cost. The number of selected neighbours is k
    # both inside and outside, since there is no mate.
    if k <= 1:
        return 2*unit
    inside = unit + b[1,min(8,k)] - target[min(4,k)]
    outside = R + 2*tau[4] if k == 2 else b[0,min(9,k)]
    return inside + outside


def other(k):
    return max(slot(i,K,k) for i in (0,1) for K in range(10))


def unpaired(k,d):
    extra = k*sum(max(slot(i,k,h) for h in range(5)) for i in (0,1))
    return single(k) + extra + d*other(k)


def mixed(d,q,e,r):
    # A degree-d unmatched vertex x has q full matching edges among
    # its d neighbours. Its matched neighbour y has r full matching
    # edges among the e-1 neighbours other than y's own mate.
    for u,a in split(d+1,q):
        if u == 0:
            continue
        for v,n in split(e,r):
            if v != 1:  # x is always a single occurrence at y
                continue
            for same in range(min(a,n)+1):
                for opposite in range(min(a,n)-same+1):
                    l = same+opposite
                    dist = table(same,opposite,a-l,n-l)
                    total = 0
                    for (x,y),weight in dist.items():
                        for i,j in product((0,1),repeat=2):
                            k = q+x+(u == 1)*j
                            h = r+y+i
                            total += weight*(j*slot(i,k,h)+i*slot(j,h+1-j,k))
                    # Spend y's original single-occurrence allowance.
                    yield u, Fraction(total,4*sum(dist.values()))-prices[e,r][1]


def mean(d,q,fun):
    n = d-2*q
    return Fraction(sum(comb(n,k)*fun(q+k) for k in range(n+1)), 2**(n+1))


count = 0
U = {}
for d in range(3,21):
    options = []
    for q in range(d//2+1):
        if d >= 12:
            options.append(mean(d,q,lambda k: unpaired(k,d))/unit)
            continue
        special = (d,q) == (3,1)
        costs = {1:[0], 2:[] if special else [0]}
        for e,r in profiles:
            for u,cost in mixed(d,q,e,r):
                # Both ends of the full pair have degree 3 and no
                # complete pair among their two other neighbours.
                if special and u == 2 and (e,r) != (3,0):
                    continue
                costs[u].append(cost)
                count += 1
        if special:
            assert max(costs[2]) < 0
        pay = (d-2*q)*max(costs[1]) + 2*q*max(costs[2])
        options.append((mean(d,q,single)+pay)/unit)
    U[d] = max(options)
    print("degree", d, "surcharge at most", U[d]-P[d])
    assert U[d] <= P[d]+lam
print("mixed edge profiles", count)

assert count == 13357

# The degree-21 lower-tail test, with k < 7. For larger d every
# binomial point in this upper bound decreases, even with a factor d.
for m,fun in [(1,high),(0,unpaired)]:
    n = 21-m
    W = max(fun(k,0) for k in range(7,10))
    tail = sum(comb(n,k)*(max(0,fun(k,0)-W)+21*other(k)) for k in range(7))
    assert Fraction(W*2**n+tail,unit*2**(n+1)) <= P[20]+(1-m)*lam

J = {d:(cost+lam)/(1+2*lam) for d,cost in P.items()}
assert sum(J[d] for d in range(3,11)) < Fraction(3997695,10**6)
for q,limit in [(4,80055),(5,104420),(6,129187)]:
    # At most m occurrences of each degree, in decreasing price order.
    limit = Fraction(limit,10000)
    assert 2*q <= limit <= 2*q+1
    price = sum(J[d] for d in range(3,2*q+3)) + (limit-2*q)*J[2*q+3]
    assert price < q
    print("quartile", q, "through", limit, "exact deficit", q-price)
