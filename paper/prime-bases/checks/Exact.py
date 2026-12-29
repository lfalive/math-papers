"""Independent finite checks for the sparse-basis arguments. No dependencies."""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from collections import Counter


def require(x, *witness):
    if not x:
        raise ArithmeticError(witness)


def coupling():
    count = 0
    for a, b in product(range(1, 8), repeat=2):
        pa, pb = F(a, 8), F(b, 8)
        law = {(i, j): (pa if i else 1 - pa) * (pb if j else 1 - pb)
               for i, j in product(range(2), repeat=2)}
        s = pa * pb
        for step in range(9):
            rho = s * step / 8
            down = rho * (1 - s) / (s * (1 - rho))
            require(0 <= down <= 1)
            for pos, mass in law.items():
                if pos == (1, 1):
                    mixed = rho + (1 - rho) * s * (1 - down)
                else:
                    mixed = (1 - rho) * (mass + s * down * mass / (1 - s))
                require(mixed == mass, a, b, step, pos)
            count += 1
    return count


def sieve():
    hits = 0
    for n, q in product(range(0, 40, 2), range(27)):
        primes = [5, 7, 11]
        g = {}
        for ell in primes:
            bad = sum((p * v * (q + p - v) * (n - q - p + v)) % ell == 0
                      for p, v in product(range(ell), repeat=2))
            k = 4 - int(n % ell == 0)
            require(k * ell - k * (k - 1) // 2 <= bad <= k * ell, n, q, ell)
            g[ell] = F(bad, ell * ell)
        ds = {prod(p for p, bit in zip(primes, bits) if bit): sum(bits)
              for bits in product(range(2), repeat=3)}
        gd = {d: prod(g[p] for p in primes if d % p == 0) for d in ds}
        h = {d: prod(g[p] / (1 - g[p]) for p in primes if d % p == 0) for d in ds}
        for cutoff in (8, 15, 40, 80, 400):
            support = [d for d in ds if d <= cutoff]
            total = sum(h[d] for d in support)
            weights = {d: (-1) ** ds[d] / (total * gd[d]) *
                       sum(h[m] for m in support if m % d == 0) for d in support}
            value = sum(weights[d] * weights[e] * gd[d * e // gcd(d, e)]
                        for d, e in product(support, repeat=2))
            require(weights[1] == 1 and value == 1 / total, n, q, cutoff)
            hits += 1
    return hits


def subsets(items):
    for bits in product(range(2), repeat=len(items)):
        yield {x for x, flag in zip(items, bits) if flag}


def recursive():
    # Small finite instance with two ranges and an exclusion from a later partner.
    partners = {31: 5, 41: 3, 73: 7, 89: 3}
    forced = set(partners) | {1, 3}
    target = {q + p: (q, p) for q, bound in partners.items() for p in range(1, bound + 1, 2)}
    require(len(target) == 11)
    for t, (q, p) in target.items():
        require(all(q in (x, t - x) for x in forced if t - x in forced), t)
        require(all(x <= q for x in forced if x <= t), t)
    cases = 0
    for drawn in subsets((5, 7, 13, 15, 21, 29)):
        source = forced | drawn | {9, 11, 17, 23, 25, 27, 33, 39, 45, 49, 51, 63, 75}
        possible = [t for t, (q, p) in target.items() if p in source]
        blocked = {x for x in source for t in possible
                   if t - x in forced and t - x >= x > target[t][1]}
        available = source - blocked
        require(forced <= available)
        for chosen in subsets(possible):
            kept = set()
            for x in sorted(available):
                if any(t - x in available and t - x <= x and target[t][0] != x
                       and target[t][1] in kept for t in chosen):
                    continue
                kept.add(x)
            require(forced <= kept)
            sums = Counter(x + y for x in kept for y in kept if x <= y)
            for t in chosen:
                q, p = target[t]
                if p in kept:
                    require(q in kept and sums[t] == 1, drawn, chosen, t)
            cases += 1
    return cases


if __name__ == "__main__":
    print("Two-bit laws", coupling())
    print("Sieve weights", sieve())
    print("Designation tests", recursive())
