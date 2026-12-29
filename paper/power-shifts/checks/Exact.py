"""Exact integer cross-checks for the sample and numerical arguments.
Only the Python standard library is needed for this file.
"""
from fractions import Fraction as Q
from math import gcd, isqrt


def conv(a, b, plus=True):
    n = len(a)
    return [sum(x*b[((t-i) if plus else (t+i)) % n]
                for i, x in enumerate(a)) for t in range(n)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def examples():
    tests = 0
    for n in (32, 36, 40, 48, 60, 64):
        for k in range(1, 11):
            u = [(i**3 + k*i + 3) % 11 - 5 for i in range(n)]
            g = [(i*i + i*k + 1) % 5 - 2 for i in range(n)]
            corr = conv(u, u, False)
            v = [x*x for x in corr]
            for width in (2, 3, 4, 5, 7):
                win = [max(0, width - min(i, n-i)) for i in range(n)]
                assert max(conv(v, win)) == dot(v, win)
                tests += 1
            for h in range(2, min(7, (n-1)//8)+1):
                w = [(i*k+3) % 7 if i <= h else 0 for i in range(n)]
                m = conv(w, w, False)
                r = sum(w[j]*abs(sum(g[i]*u[(i+2*j) % n]
                                       for i in range(n))) for j in range(n))
                for s in (1, 2, 4):
                    assert max(m) == m[0]
                    a = sum(abs(corr[(2*t) % n]) for t in range(-s*h, s*h+1))
                    assert r**(2*s) <= dot(g, g)**s * dot(u, u)**(s-1)*m[0]*a
                    for e in range(1, h+1):
                        m0 = sum(x for i, x in enumerate(w) if 2*i % e == 0)
                        count = 1 + 2*(s*h//(e//gcd(e, 2)))
                        assert m0**(2*s) <= m[0]*count
                        tests += 1
                    m = conv(m, m)
    return tests


def bounds(r):
    x = (r-1)/(r+1)
    v = sum(2*x**i/i for i in range(1, 36, 2))
    return v, v+2*x**37/(37*(1-x*x))


def coarse():
    # A smaller full histogram with a common exact denominator.
    z, scale = 1001, 100000
    primes = [p for p in range(3, z+1, 2)
              if all(p % d for d in range(3, isqrt(p)+1, 2))]
    def cdf(up):
        hist, den = [1]+[0]*scale, 1
        for p in primes:
            a, b = bounds(Q(p-1, p-2))
            assert int(scale*a) == int(scale*b)
            w = int(scale*a) + up
            for i in range(scale, w-1, -1):
                hist[i] = (p-2)*hist[i] + 2*hist[i-w]
            for i in range(min(w, scale+1)):
                hist[i] *= p-2
            den *= p
        for i in range(1, len(hist)):
            hist[i] += hist[i-1]
        return hist, den
    a, den = cdf(0)
    b, den2 = cdf(1)
    assert den == den2
    i, j = 76374, 76738
    assert 2*a[i] < den
    low = sum(b[j-100*(h+2)]*5*3**(h-1)*8**(30-h) for h in range(1, 31))
    assert 2*low > den*8**30
    assert bounds(Q(2146, 1000))[1] < Q(i, scale)
    assert bounds(Q(2155, 1000))[0] > Q(j, scale)
    print(len(primes), "odd primes, 2.146 < M_2 < 2.155")


if __name__ == "__main__":
    print(examples(), "finite comparisons")
    coarse()
