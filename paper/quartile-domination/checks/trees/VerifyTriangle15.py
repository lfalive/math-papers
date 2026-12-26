"""Exact checks for the triangle extension of the short-cycle argument."""
from fractions import Fraction as Q
from functools import lru_cache
from VerifyGirth15 import p, r, CAP, binom, proposal, rows, others, SCALE, ERROR, K

if not __debug__:
    raise RuntimeError("Run without -O")

W = {d: Q(v, 10000) for d, v in enumerate(
     [54, 170, 350, 459, 500, 505, 502, 474, 441, 396, 330, 277, 230, 157, 81], 3)}
D = max(W)
LOSS = Q(12, 1000)
RATE = Q(67, 1000)
assert D == 17 and K == 23 and p == Q(57, 200) and p+r == 1
assert CAP == {j: p/r if j <= 13 else Q(304,1000) for j in W}


def active(I, raw):
    alpha = 1-Q(I, SCALE)
    mix = [(r*a+p*b)/SCALE for a,b in zip(*raw)]
    diff = [Q(a-b, SCALE) for a,b in zip(*raw)]
    E = {d: sum(t*mix[min(k,K)] for k,t in enumerate(binom(d))) for d in range(3,55)}
    L, T = {}, {}
    for d, w in W.items():
        L[d] = sum(t*(mix[k]-mix[k+1]) for k,t in enumerate(binom(d-1)))-w/r
        T[d] = alpha-sum(t*diff[k] for k,t in enumerate(binom(d)))+w/r
        assert L[d] >= Q(69 if d <= 13 else 55, 1000)
    assert T[3] < min(L[d] for d in W if d <= 13)
    assert alpha-sum(t*diff[k] for k,t in enumerate(binom(18))) < Q(564,1000)
    assert alpha-sum(t*diff[k] for k,t in enumerate(binom(19))) < Q(605,1000)
    edge_rate = p-r*Q(304, 1000)
    assert 9*edge_rate/(1-edge_rate) >= p/r

    @lru_cache(None)
    def average(i, d, a, b, shift):
        # b pairs have a central label of 0. Their adaptive neighbours use
        # rate p+p*cap. Another a neighbours use p-r*cap.
        cap = p/r if d > 3 else Q(304, 1000)
        if a:
            rate = p-r*cap
            x = average(i, d, a-1, b, shift)
            y = average(i, d, a-1, b, shift+1)
        elif b:
            rate = p+p*cap
            x = average(i, d, a, b-1, shift)
            y = average(i, d, a, b-1, shift+1)
        else:
            return Q(raw[i][shift], SCALE)
        return x+rate*(y-x)

    @lru_cache(None)
    def total(d, n, a, b, shift):
        return tuple(sum(t*average(i, d, a, b, shift+j) for j,t in enumerate(binom(n)))
                     for i in (0,1))

    @lru_cache(None)
    def proposal_table(d, ell):
        return proposal(d, ell)

    @lru_cache(None)
    def local(d, ell, a, b):
        # a effective pairs among ell own labels, b among the remaining
        # d-h-ell. The h-a-b unmatched active neighbours also have rate p,
        # so their number need not be retained.
        n = d-ell-a-2*b
        assert n >= 0
        value = Q()
        z = proposal_table(d, ell)
        for j, x in enumerate(binom(a)):
            for k, y in enumerate(binom(b)):
                m = j+k
                for u, t in enumerate(binom(ell-a)):
                    s0, s1 = total(d, n, m, a+b-m, m+u)
                    value += x*y*t*(s0+z[j+u]*(s1-s0))
        return E[d]-value

    cases = 0
    for d in W:
        for h in range(min(d,int(T[d]//min(L.values())))+1):
            dev = RATE*(h*L[d]-min(T[d],h*max(L.values())))
            for ell in range(d-h+1):
                for a in range(min(ell,h)+1):
                    for b in range(min(d-h-ell,h-a)+1):
                        assert local(d,ell,a,b)+dev+LOSS*(d-h-ell) >= W[d], (d,h,ell,a,b)
                        cases += 1
    prices = [p*alpha+E[d]-W.get(d,0) for d in E]
    assert min(prices)>0 and all(x>=y for x,y in zip(prices,prices[1:]))
    upper = sum(prices)+52*ERROR
    assert cases == 7583 and sum(W.values()) == Q(2463,5000)
    print("active cases", cases, "weights", sum(W.values()))
    print("base with errors", float(upper))
    assert upper < Q(1498164,100000)
    assert upper+2*LOSS*Q(3,4) < 15

def separate(raw):
    # For a block of t direct neighbours and one active neighbour, compare
    # the active neighbour with an independent copy of its indicator.
    count = 0
    for i in (0,1):
        delta = [a-b for a,b in zip(raw[i],raw[i][1:])]
        assert all(a>=b>=0 for a,b in zip(delta[1:],delta[2:]))
        for ell in range(1,D+1):
            # The uncapped proposal. Capping only multiplies the covariance
            # by a factor in [0,1].
            left = p
            z = []
            for mass in binom(ell):
                z.append(min(left/mass,1))
                left -= z[-1]*mass
            assert left == 0 and all(a>=b for a,b in zip(z,z[1:]))
            for seen in (0,1):
                for t in range(1,ell-seen+1):
                    terms = [sum(v*z[j+u+seen*i] for u,v in enumerate(binom(ell-t-seen)))
                             for j in range(t+1)]
                    mean = sum(x*y for x,y in zip(terms,binom(t)))

                    def cov(c):
                        return sum(y*(x-mean)*delta[c+j] for j,(x,y) in enumerate(zip(terms,binom(t))))

                    assert cov(1) >= 0
                    assert cov(0) + max(0,9-t)*p/r*cov(1) >= 0, (i,ell,seen,t)
                    count += 1
    print("block comparisons", count)
    assert count == 578


if __name__ == "__main__":
    I, raw = rows()
    active(I,raw)
    separate(raw)
    others(I,raw)
    print("All arithmetic checks passed.")
