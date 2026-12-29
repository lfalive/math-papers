"""Integer checks for the delayed integral, translation cost and residue bounds."""
from array import array
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod

SCALE = 10**15


def enclosure(width):
    """Store outward-rounded bounds for SCALE * v(t) at width+1 consecutive points."""
    assert width % 50 == 0
    size = width + 1
    low = array("Q", [SCALE]) * size
    high = array("Q", [SCALE]) * size
    for j in range(width, 259 * width // 50):
        # The cell for width+j+1 replaces j, the oldest input.
        out = j % size
        left = (j - 1) % size
        low[out] = low[left] + low[out] // (j + 1)
        high[out] = high[left] + (high[(j + 1) % size] + j - 1) // j
    return low[out] - SCALE, high[out] - SCALE


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def translations():
    tests = 0
    for m in range(1, 7):
        for B in subsets(range(1, m + 1)):
            for D in subsets(range(0, m + 1)):
                if not D:
                    continue
                direct = sum(u + a == v + c for a in D for c in D if a != c
                             for u in B for v in B)
                U = Counter(u + a for u in B for a in D)
                diagonal = len(B) * len(D)
                assert direct + diagonal == sum(n * n for n in U.values())
                if D == tuple(range(len(D))):
                    tri = sum(max(0, len(D) - abs(u - v)) for u in B for v in B)
                    assert tri == direct + diagonal
                    cap = max((sum(z - len(D) < v <= z for v in B) for z in U),
                              default=0)
                    assert direct <= diagonal * cap
                tests += 1
    return tests


def residues():
    tests = 0
    for H in range(1, 11):
        for E in subsets(range(1, H + 1)):
            scores = []
            harmonic = Fraction(0)
            for Q in range(1, H + 1):
                harmonic += Fraction(1, Q)
                counts = Counter(h % Q for h in E)
                scores.append(Q * max(counts.values(), default=0))
                bound = len(E) * (H * Q * Q * harmonic + Q**4)
                assert sum(scores)**2 <= bound
                for threshold in set(scores):
                    hits = sum(t >= threshold for t in scores)
                    assert (hits * threshold)**2 <= bound
                tests += 1
    return tests


def factors(x):
    return {p for p in range(2, x + 1) if not x % p
            and all(p % d for d in range(2, p))}


def mu(x):
    primes = factors(x)
    return (-1)**len(primes) if prod(primes) == x else 0


def smooth_convolution():
    tests = 0
    for z in range(12):
        for x in range(2, 181):
            lhs = mu(x) if min(factors(x)) > z else 0
            rhs = sum(mu(x // d) for d in range(1, x + 1)
                      if x % d == 0 and max(factors(d), default=0) <= z)
            assert lhs == rhs
            tests += 1
    return tests


def local_factors():
    tests = 0
    for m in range(4, 42, 2):
        for z in (0, 1, 2, 3, 4, 5, 7):
            primes = {p for p in (2, 3, 5, 7) if p <= z}
            for q in range(1, 25):
                Q = factors(q)
                joint = primes | Q
                period = lcm(prod(primes), q)
                # Complete set of Ramanujan denominators on joint prime support.
                # The product is zero or the constant multiplier below.
                multiplier = prod(Fraction(p, p - 1) for p in joint)
                totals = Counter(x % q for x in range(period)
                                 if gcd(x, prod(primes)) == 1 and
                                 gcd(m - x, prod(joint)) == 1)
                nu = {p: (1 if m % p == 0 else 2) for p in joint}
                R = q * prod(1 - Fraction(nu[p] if p <= z else 1, p) for p in Q)
                base = prod(Fraction(p - nu[p], p - 1) for p in primes)
                for a in range(q):
                    ok = gcd(m - a, q) == gcd(a, prod(primes & Q)) == 1
                    exact = Fraction(totals[a], period) * multiplier
                    assert exact == (Fraction(base, R) if ok else 0)
                    if Q <= primes:
                        product = prod(Fraction(p * (p - nu[p]), (p-1)**2)
                                       for p in primes)
                        density = prod(Fraction(p - 1, p) for p in primes)
                        assert base == density * product
                    tests += 1
    return tests


if __name__ == "__main__":
    for width, expected in [(10**4, (2469702682589280, 2469937371262103)),
                            (10**6, (2469818846269856, 2469821198740261))]:
        result = enclosure(width)
        assert result == expected
        print("Grid", width, "outward multiples of 1/10^15", result)
    print(translations(), "translation checks")
    print(residues(), "residue checks")
    print(smooth_convolution(), "Mobius convolution checks")
    print(local_factors(), "local factor checks")
