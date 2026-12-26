"""Exact price checks for the perfect-matching bound in Anchor4.md."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path
import json

from Verify16 import LOG, SCALE, log_bounds

if not __debug__:
    raise RuntimeError("Run without -O")

C = json.loads(Path(__file__).with_name("Anchor4.json").read_text(encoding="ascii"))
Q = C["Q"]  # pair, then singleton at 2, 3, and >= 4
N = len(Q) + 1
assert all(len(row) == 4 and min(row) == row[0] >= 0 for row in Q)
assert all(type(z) is int for row in Q for z in row)
SINGLE = (2, 3, 4)


def intercept(col):
    h = 1 if col else 2
    logs = [(0, 0)] + [log_bounds(j, N) for j in range(1, N)]
    total = 0
    for j, row in enumerate(Q):
        w = row[col]
        if w:
            area = (j+1)*logs[j+1][0] - j*logs[j][1] - LOG
            total += w * (LOG + log_bounds((h+1)*SCALE, w)[0] + h*area)
    return total // (N*LOG)


R = intercept(0)
sigma = {h: intercept(h-1) for h in SINGLE}
beta = dict(zip(SINGLE, C["rebate"]))
tau = dict(zip(SINGLE, C["tau"]))
assert 0 < R < SCALE and all(
    0 <= beta[h] <= sigma[h] <= SCALE and R <= tau[h] and
    sigma[h]-beta[h] <= tau[h]+R for h in SINGLE)
assert all(type(x) is int for x in [*beta.values(), *tau.values()])


def chi(i, K, h):
    """Slot for a selected neighbor. h=0,1 blocked, h>=4 normalized."""
    if K == 2 and not i:
        return (tau[min(h, 4)] if h >= 2 else 0) - tau[4]
    if K < 3-i or K >= 9-i or h >= 4:
        return 0
    x = C["slots"+str(i)][K-3+i][max(h-1, 0)]
    assert type(x) is int
    return x


@lru_cache(None)
def cost(col, s, u):
    """Upper integral for one group. The pair column is zero."""
    if s == 0 and u < 2:
        assert col == 0
        return R
    assert s >= 0 and u >= 0
    values = []
    for j in range(N):
        if u < 2:
            den, bad = N**s, j**s
        else:
            den = N**(s+2*u)
            bad = j**(s+2*u-2) * (u*N*N-(u-1)*j*j)
        values.append(log_bounds(den, den-bad)[1])
    total = sum(row[col]*(values[j]+values[j+1]) for j, row in enumerate(Q))
    return (total + 2*N*LOG-1) // (2*N*LOG)


def patterns(i, K):
    # B blocked, r = incident to an edge of the auxiliary multigraph,
    # a own partner also present, P other pairs, L single occurrences.
    slot_min = min(chi(i, K, h) for h in SINGLE)
    for B in range(K+1):
        for r in range(i+1):
            for a in range(min(r, K-B)+1):
                for P in range((K-B-a)//2+1):
                    L = K-B-a-2*P
                    price = (beta[min(4, K)] if r else 0) - B*chi(i, K, 0)
                    if B+r >= 2:
                        yield price - (K-B)*slot_min
                        continue
                    g = B+r  # individual occurrences strong if g = 1
                    own = 2*i+r
                    s = own + 3*P + 2*g*L
                    u = (1-g)*L
                    if P:
                        price += P*(cost(0, s-3, u)-2*slot_min)
                    if L:
                        if u == 1:  # ignore a lone weak group
                            price -= L*slot_min
                        else:
                            price += L*max(cost(h-1, s-2*g, u-1+g)-chi(i, K, h)
                                           for h in SINGLE)
                    if i:
                        price += cost(0 if r else min(4, K)-1, s-own, u)
                        price -= a*slot_min
                    yield price


b = {}
count = 0
for i in (0, 1):
    for K in range(3-i, 10-i):
        prices = list(patterns(i, K))
        count += len(prices)
        b[i, K] = max(prices)
print("scale", SCALE, "N", N, "R", R, "sigma", sigma)
print("patterns", count, "charges", b)


def base(k):
    """Twice the expected cost conditional on k nonmate hits."""
    if not k:
        return 2*SCALE
    if k == 1:
        return SCALE + R + 2*tau[4]
    t = min(k, 8)
    return SCALE + b[0, t+1] + b[1, t] - sigma[min(4, t)]


@lru_cache(None)
def binom(n):
    assert n >= 0
    return tuple(comb(n, j) for j in range(n+1))


def average(d, q, twice):
    n = d-1-2*q
    return Fraction(sum(z*twice(q+j) for j, z in enumerate(binom(n))), 2**(n+1))


@lru_cache(None)
def joint(a, b, same, opp):
    # same and opposite free labels, all remaining labels independent
    table = defaultdict(int)
    for i, x in enumerate(binom(same)):
        for j, y in enumerate(binom(opp)):
            for r, z in enumerate(binom(a-same-opp)):
                for t, w in enumerate(binom(b-same-opp)):
                    table[i+j+r, i+opp-j+t] += x*y*z*w
    mass = 2**(a+b-same-opp)
    assert sum(table.values()) == mass
    return mass, [(k, h, z) for (k, h), z in table.items()]


def incidences(d, q, m):
    # m is 1 for a matching edge and 0 otherwise.
    free = d-1-2*q
    p, u, t = edges[d, q]
    if m:
        yield free, 0, p
    else:
        if free:
            yield free-1, 1, u
        if q:
            yield free, 0, t


def check_edges():
    count = 0
    for d, q in edges:
        for e, r in edges:
            if (e, r) < (d, q):
                continue
            for m in (0, 1):
                for a, f, x in incidences(d, q, m):
                    for n, g, y in incidences(e, r, m):
                        # table of sums over allowed endpoint orientations
                        table = {}
                        for u in range(a+1):
                            for v in range(n+1):
                                cost = 0
                                for i in (0, 1):
                                    for j in ((1-i,) if m else (0, 1)):
                                        k = q+u+f*j
                                        h = r+v+g*i
                                        cost += j*chi(i, k+1-i, h) + i*chi(j, h+1-j, k)
                                table[u, v] = cost
                        for same in range(min(a, n)+1):
                            for opp in range(min(a, n)-same+1):
                                mass, joint_table = joint(a, n, same, opp)
                                total = sum(z*table[k, h] for k, h, z in joint_table)
                                assert total <= mass*(4-2*m)*(x+y), (d,q,e,r,m,same,opp)
                                count += 1
    return count


def small_degree():
    out = {}
    for d in range(3, 12):
        payments = []
        for q in range((d+1)//2):
            p, u, t = edges[d, q]
            payments.append(average(d, q, base) + p + (d-1-2*q)*u + 2*q*t)
        out[d] = max(payments)
    return out


def large_degree():
    # Both directions of every incident edge can be charged to this point.
    def own(k):
        total = base(k)
        for i in (0, 1):
            K = k+1-i
            total += K*max(chi(i, K, h) for h in range(5))
        return total

    def other(k):
        return max(chi(i, K, k) for i in (0, 1) for K in range(11))

    assert all(other(k) >= 0 for k in range(5))
    assert other(4) == 0
    for d in range(12, 21):
        values = [average(d, q, lambda k: own(k)+d*other(k)) for q in range((d+1)//2)]
        print("degree", d, max(values)/SCALE)
        assert max(values) < 2*SCALE//5
    # d >= 21. For k >= 4 use the largest entry (constant from 8 on).
    cap = max(own(k) for k in range(4, 9))
    d = 21
    tail = sum(comb(d-1, k)*(max(0, own(k)-cap)+d*other(k)) for k in range(4))
    assert Fraction(cap, 2)+Fraction(tail, 2**d) < 2*SCALE//5
    print("degrees >=21", (Fraction(cap, 2)+Fraction(tail, 2**d))/SCALE)


# Per-incidence allowances in the file plus 10^-7 for rounding.
edges = {}
for d, q, p, u, t in C["edge"]:
    assert all(type(z) is int and z >= 0 for z in (d, q, p, u, t))
    edges[d, q] = p+1000, u+1000, t+1000
assert set(edges) == {(d, q) for d in range(3, 12) for q in range((d+1)//2)}
edge_count = check_edges()
print("edge configurations", edge_count)
assert count == 371 and edge_count == 14911
price = small_degree()
large_degree()
for d in price:
    print("degree", d, float(price[d]/SCALE))
assert price[11] <= price[10] and 2*SCALE//5 <= price[10]
assert all(price[d] >= price[d+1] for d in range(3, 10))
total = sum(price[d] for d in range(3, 11))/SCALE
print("total", total, float(total))
assert total < Fraction(39974, 10000)
