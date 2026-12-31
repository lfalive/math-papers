"""Exact rational checks for the finite dissociated-selection bound."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb


def require(test):
    if not test:
        raise AssertionError("finite selection check failed")


@lru_cache(None)
def central(j, width):
    require(2 <= j and j % 2 == 0 and width >= 1)
    r = j*(width-1)//2
    return sum((-1)**a*comb(j, a)*comb(r-a*width+j-1, j-1)
               for a in range(r//width+1))


def failure(s, L, short, cutoff=None):
    ans = Fraction()
    for j in range(2, s+1, 2):
        t = j if cutoff is None else min(cutoff, j)
        first = 2**(j-t)*central(t, 2*L)
        second = comb(j, j//2)*central(t, L) if short else first
        ans += Fraction(comb(s, j)*(first+second), 2*L**t)
    return ans


def minimum(s, short, cutoff=None, extra=0):
    def test(L):
        return failure(s, L, short, cutoff)+Fraction(extra, L) < 1
    lo, hi = 1, 3**s+extra+1
    while hi-lo > 1:
        m = (lo+hi)//2
        if test(m):
            hi = m
        else:
            lo = m
    require(not test(hi-1) and test(hi))
    return hi


def tiny():
    tested = 0
    for w in range(1, 10):
        table = [1]
        for j in range(1, 21):
            coeff = [0]*(len(table)+w-1)
            for i, c in enumerate(table):
                for v in range(w):
                    coeff[i+v] += c
            table = coeff
            if j % 2 == 0:
                require(central(j, w) == max(table) == table[len(table)//2])
                tested += 1
    return tested


def sidon(s):
    a = 2*s*comb(s-1, 2)
    b = 2*comb(s, 2)**2-comb(s, 2)
    c = s*max(comb(h+1, 2)*(s-h) for h in range(s+1))
    pq = [(i, j) for i in range(s) for j in range(s)]
    require(b == sum(i != k and j != l and not (i == j and k == l)
                     for (i, j), (k, l) in combinations(pq, 2)))
    require((a, b, c) == (2184, 16471, 3150))
    return a+b+c


def thirds(s, L):
    total = Fraction()
    q0 = 1
    for j in range(1, s+1):
        q0 = 2**(j-1)-q0
        if j % 2 == 0:
            require(3*q0 == 2**j+2)
            total += Fraction(comb(s, j)*(q0+comb(j, j//2))*central(j, L), 2*L**j)
    return total


def mixed(L):
    require(3*central(4, L) == 2*L**3+L)
    return thirds(14, L)+Fraction(9009, L)+Fraction(16016*central(4, L), L**4)


def simultaneous():
    s = 14
    pq = [(i, j) for i in range(s) for j in range(s)]
    first = [(i, j, k, l) for (i, j), (k, l) in combinations(pq, 2)
             if i != k and j != l and not (i == j and k == l)]
    second = [(i, j, r, l) for i in range(s) for j in range(i, s)
              for l in range(j+1, s) for r in range(s)]
    require((len(first), len(second)) == (16471, 6370))
    for family, count in [(first, 12012), (second, 4004)]:
        require(sum(len(set(t)) == 4 for t in family) == count)
        for i, j, k, l in family:
            # Coefficients after replacing q_h by a_h-p_h, up to a sign.
            pos = [i, l] if family is first else [i, j, k]
            neg = [j, k] if family is first else [l]
            require(any(pos.count(t) != neg.count(t) for t in set(pos+neg)))
    require(2184+len(first)+len(second)-12012-4004 == 9009)
    require(thirds(14, 321786) >= 1 > thirds(14, 321787))
    require(mixed(341472) >= 1 > mixed(341473))
    require(1-mixed(342108) > Fraction(185, 100000))
    print("Coprime to three", 321787, "joint Sidon", 341473)
    print("Joint success in billionths at 342108", (1-mixed(342108))*10**9//1)


def main():
    simultaneous()
    print("Small central coefficients", tiny())
    for s in range(10, 17):
        t = [minimum(s, short, r) for short in (False, True) for r in (None, 8)]
        print(s, *t)
        if s == 14:
            require(t == [539637, 581580, 410287, 441220])
    extra13 = 2*13*66+2*78**2-78+13**2*78
    require(extra13 == 26988)
    require(failure(13, 342109, True) + Fraction(extra13, 342109) < Fraction(1, 2))
    extra = sidon(14)
    bound = minimum(14, True, extra=extra)
    require(bound == 432092)
    print("Joint Sidon", extra, bound)
    for L, fee in [(410287, 0), (411000, 0), (432092, extra)]:
        success = 1-failure(14, L, True)-Fraction(fee, L)
        print("L", L, "extra", fee, "success in billionths", success*10**9//1)


if __name__ == "__main__":
    main()
