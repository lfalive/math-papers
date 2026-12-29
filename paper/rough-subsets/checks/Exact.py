"""Exact small-instance checks for Sections 6-10, with no third-party modules."""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod


def slices():
    # Use two dependent coordinates and rational measures of mass <= 1.
    checked = 0
    for q, p in [(3, 5), (3, 7), (5, 7)]:
        coords = list(product(range(q), range(p)))
        for seed in range(1, 10):
            weights = {(i, j): (i * j + seed * i + 3 * j * j + seed) % 11
                       for i, j in coords}
            denom = sum(weights.values()) + seed
            mu = {pt: F(w, denom) for pt, w in weights.items()}
            s = sum(mu.values())
            density = q * p * max(mu.values())
            x = [s - q * sum(mu[i, j] for j in range(p)) for i in range(q)]
            y = [s - p * sum(mu[i, j] for i in range(q)) for j in range(p)]
            assert sum(x) == sum(y) == 0
            var = sum(u * u for u in x) / q + sum(u * u for u in y) / p
            assert var <= density * s
            for a, b in coords:
                mass = s - x[a]
                score = mass - p * q * mu[a, b]
                left = sum(mu[i, j] * (1 - q * (a == i)) * (1 - p * (b == j))
                           for i, j in coords)
                assert left == y[b] - score and abs(score) <= density
                checked += 1
    return checked


def deletions():
    checked = 0
    for primes in [(3,), (5,), (7,), (3, 5), (3, 7), (5, 7), (3, 5, 7)]:
        modulus = prod(primes)
        units = {r for r in range(modulus) if all(r % p for p in primes)}
        opposite = lambda u: (2 - u) % modulus
        allowed = {u for u in units if opposite(u) in units}
        assert len(allowed) == prod(p - 2 for p in primes)
        choices = sorted(allowed)
        paired = [1] + [u for u in choices if u < opposite(u)]
        for a in range(len(units) + 1):
            left = set(choices[:a])
            for b in range(len(units) + 1):
                right = {opposite(u) for u in choices[a:a+b]}
                remain = {u for u in allowed if u not in left and opposite(u) not in right}
                assert len(remain) == max(0, len(allowed) - a - b)
                checked += 1
            cut = set(paired[:a])
            remain = {u for u in allowed if u not in cut and opposite(u) not in cut}
            assert len(remain) == max(0, len(allowed) - 2 * a + (a > 0))
            checked += 1
    return checked


def random_cut():
    # Integer form of the variance identity (23) using Ramanujan sums.
    checked = 0
    for primes in [(3,), (5,), (3, 5), (5, 7), (3, 5, 7)]:
        modulus = prod(primes)
        beta = F(prod(p - 1 for p in primes), modulus)
        for mask in range(1, 128):
            points = [i for i in range(7) if mask & (1 << i)]
            counts = [sum(gcd(x - c, modulus) == 1 for x in points)
                      for c in range(modulus)]
            assert F(sum(counts), modulus) == beta * len(points)
            left = sum((count - beta * len(points))**2 for count in counts) / modulus
            right = F(0)
            for d in range(2, modulus + 1):
                if modulus % d:
                    continue
                factors = [p for p in primes if d % p == 0]
                phi = prod(p - 1 for p in factors)
                total = sum(prod((p - 1 if (x - y) % p == 0 else -1) for p in factors)
                            for x in points for y in points)
                right += F(total, phi * phi)
            assert left == beta**2 * right
            checked += 1
    return checked


def boxes():
    checked = 0
    for m, n in [(2, 4), (3, 3), (3, 4)]:
        for rows in product(range(1 << n), repeat=m):
            pairs = sum(row.bit_count() for row in rows)
            hit = any((x & y).bit_count() >= 2 for i, x in enumerate(rows)
                      for y in rows[i + 1:])
            assert hit or pairs**2 <= m * (n * n + pairs)
            checked += 1
    return checked


def exchanges():
    checked = 0
    for first in range(2, 9):
        for last in range(first, 81, first):
            for d in range(first, last + 1, first):
                if last % d:
                    continue
                for u, a, b in product(range(0, last, first), range(first), range(first)):
                    if a == b:
                        continue
                    v = u + last
                    q1, r1 = divmod(u + b, d)
                    q2, r2 = divmod(v + a, d)
                    assert q1 != q2 and r1 != r2
                    assert (q1 * d + r2, q2 * d + r1) == (u + a, v + b)
                    checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks")
    counts = {f.__name__: f() for f in (slices, deletions, random_cut, boxes, exchanges)}
    print(counts, "total", sum(counts.values()))
