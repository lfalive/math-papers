"""Finite checks for Sections 21--28. No analytic estimate is inferred."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions.")


@cache
def divisors(n):
    return tuple(j for j in range(1, n+1) if n % j == 0)


@cache
def mobius(n):
    return 1 if n == 1 else -sum(mobius(j) for j in divisors(n)[:-1])


@cache
def phi(n):
    return sum(gcd(j, n) == 1 for j in range(n))


def ram(n, x):
    return sum(d * mobius(n//d) for d in divisors(gcd(n, x)))


def sum_primitive(f, t, x):
    if gcd(t, f) != 1:
        return 0
    return sum(phi(d)*mobius(f//d) for d in divisors(gcd(f, t-x)))


def identity():
    """(33), including imprimitive moduli and nonunit arguments."""
    count = 0
    for r in range(1, 80, 2):
        for x in range(r):
            if gcd(x, r) != 1:
                continue
            for t in range(r):
                total = Q()
                for f in divisors(r):
                    d = r//f
                    if gcd(f, d) == 1:
                        total += Q(f*mobius(d)*ram(d, t), phi(f)*phi(d)) * sum_primitive(f, t, x)
                assert total == ram(r, t-x)
                count += 1
    return count


def translation():
    """The stationarity test and the elementary root count in (35)."""
    count = 0
    for p in (3, 5, 7):
        for h in (2, 3, 4):
            j = h//2
            m = p**j
            step = p**(h-j)
            for x in range(m):
                if x % p == 0:
                    continue
                for v in range(m):
                    got = (1 + step*v*pow(x, -1, m))*x
                    assert (got - (x+step*v)) % p**h == 0
                    count += 1
            for a, b, c in product(range(m), repeat=3):
                if gcd(a, b, c, p) != 1:
                    continue
                n = sum((a*x*x+b*x+c) % m == 0 for x in range(m))
                assert n*n <= 4*m
                count += 1
        m = p
        for n, a, b, c, y in product(range(m), repeat=5):
            if gcd(y*(n-y), m) != 1:
                continue
            derivative = a*pow(y, -1, m) - b*pow(n-y, -1, m) + c
            poly = a*n + (-a-b+c*n)*y - c*y*y
            assert (derivative*y*(n-y)-poly) % m == 0
            count += 1
        # At local frequency zero the sum of phases is c_p(n).
        # Count the coefficients of the pth roots of unity before evaluation.
        for n in range(p):
            for w in range(p):
                actual = Counter((v*n) % p for u in range(1,p)
                                 for v in range(1,p) if (u-v) % p == w)
                if w == 0:
                    assert actual == Counter((v*n) % p for v in range(1,p))
                    assert actual[0]-actual[1] == ram(p, n)
                else:
                    assert actual.total() == p-2
                count += 1
    return count


def positive():
    """The restricted expansion used in (38), before any tail bound."""
    P = 3*5*7*11

    def omega(n):
        return sum(n % p == 0 for p in (3,5,7,11))

    count = 0
    for f in divisors(P):
        factors = divisors(P//f)
        for l in (0, 2, 4):
            coefficients = {}
            for a in factors:
                cm = sum(Q(mobius(d), d) for d in factors
                         if gcd(a,d) == 1 and omega(a)+omega(d) <= l)
                coefficients[a] = Q(P*mobius(a), a*phi(P))*cm
                if l == 4:
                    assert coefficients[a] == Q(f*mobius(a), phi(f)*phi(a))
            for t in range(P):
                direct = Q(P,phi(P))*sum(mobius(d) for d in divisors(gcd(P,t)) if omega(d) <= l)
                assert direct >= 0
                if gcd(t,f) == 1:
                    assert direct == sum(cm*ram(a,t) for a,cm in coefficients.items())
                    count += 1
    return count


def projection():
    """Frequency separation, rounding and the power-of-two class projection."""
    count = 0
    for B in (2, 4, 8):
        M, V = 2**16, 8
        used = set()
        for r in range(1, B+1, 2):
            for a in range(r):
                if gcd(a, r) != 1:
                    continue
                nearest = round(Q(M*a, r))
                assert abs(nearest*r-M*a)*2 < r
                for b in range(B):
                    centre = nearest + b*(M//B)
                    for h in range(1-V, V):
                        freq = (centre+h) % M
                        assert freq not in used
                        used.add(freq)
                    count += 1
        assert all((-x) % M in used for x in used)
        for diff in range(2*B):
            # Add coefficients of equal roots and cancel opposite roots.
            v = Counter((diff*b) % B for b in range(B))
            reduced = [v[j]-v[j+B//2] for j in range(B//2)]
            assert reduced == [B*int(diff % B == 0)] + [0]*(B//2-1)
            count += 1
    return count


def reading():
    """All patterns at up to three different positions, reading either side."""
    count = 0
    for k in range(7, 11):
        X = 2**k
        all_p = range(X//8+1, X//4, 2)
        for n in range(X, 2*X, 2):
            for size in range(1,4):
                for pos in combinations(range(1,k-3),size):
                    for sides in product(range(2), repeat=size):
                        seen = Counter(tuple(((n-p if b else p) >> j) & 1
                                             for j,b in zip(pos,sides)) for p in all_p)
                        assert len(seen) == 2**size
                        assert min(seen.values())*2**size == len(all_p)
                        count += 1
    assert 80*2**16 < 3**16
    return count


if __name__ == "__main__":
    for run in (identity, translation, positive, projection, reading):
        print(run.__name__, run(), flush=True)
