"""Finite checks of the character expansions and one example. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod


def check(x):
    if not x:
        raise ValueError("identity failed")


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


def jacobi(a, m):
    check(m > 0 and m % 2 == 1)
    s = 1
    a %= m
    while a:
        while a % 2 == 0:
            a //= 2
            if m % 8 in (3, 5):
                s *= -1
        if a % 4 == m % 4 == 3:
            s *= -1
        a, m = m % a, a
    return s if m == 1 else 0


def signs(p, q, y, z):
    return jacobi(y, p), jacobi(z, p), jacobi(y, q), jacobi(z, q)


def trace_terms():
    n = 0
    for p, pp, y, yy, q, h in product([7, 11, 13], [7, 11, 13],
                                       range(4, 14), range(4, 14),
                                       range(37, 51, 2), [-8, 0, 6]):
        d = pp - p
        r, t = y - p - h, yy - p - h
        z, zz = q - r, q - t
        left = tuple(prod(row) for row in zip(signs(p, q, y, z),
                                               signs(p, q, yy, zz),
                                               signs(pp, q-d, y, z),
                                               signs(pp, q-d, yy, zz)))
        right = (jacobi(y*yy, p) * jacobi(y*yy, pp),
                 jacobi((q-r)*(q-t), p) * jacobi((q-r)*(q-t), pp),
                 jacobi(y*yy, q) * jacobi(y*yy, q-d),
                 jacobi(r*t, q) * jacobi((r-d)*(t-d), q-d))
        check(left == right)
        n += 1
    return n


def split_classes():
    for ell in [7, 11, 19, 23, 31, 43]:
        for n in range(ell):
            columns = [(jacobi(u, ell), jacobi(n-u, ell)) for u in range(ell)
                       if gcd(u * (n-u), ell) == 1]
            for i, j in [(0, 1), (1, 0), (1, 1)]:
                check(5 * sum(a**i * b**j == 1 for a, b in columns) <= 3 * len(columns))


def ramanujan(d, m):
    return prod((p-1 if m % p == 0 else -1) for p in range(2, d+1)
                if d % p == 0 and prime(p))


def projection():
    for b in [4, 8]:
        for d in range(1, 55):
            if any(d % (j*j) == 0 for j in range(2, isqrt(d)+1)):
                continue
            k = b * d // gcd(b, d)
            phi = lambda q: sum(gcd(i, q) == 1 for i in range(1, q+1))
            for m in range(10, 37, 2):
                total = sum(ramanujan(d, m-x) for x in range(k)
                            if gcd(k, x) == 1 and (m-x) % b == 1)
                check(Fraction(total, phi(k)) ==
                      Fraction(ramanujan(d, 1) * ramanujan(d, m), phi(b)*phi(d)))


def pairs():
    target, bound = 240240, 10000
    row = [(p, target-p) for p in range(bound//2+1, bound+1)
           if p % 4 == 1 and prime(p) and prime(target-p)]
    counts = Counter((jacobi(q, p), jacobi(z, y), *signs(p, q, y, z))
                     for (p, q), (y, z) in product(row, repeat=2) if p != y)
    check(set(counts) == set(product([-1, 1], repeat=6)))
    check(sum(counts.values()) == len(row)*(len(row)-1))
    return target, bound, len(row), len(counts), min(counts.values()), max(counts.values())


if __name__ == "__main__":
    print("four-entry products", trace_terms())
    split_classes()
    projection()
    print("target, scale, pairs, patterns, minimum, maximum", pairs())
