"""Exact counts for the two-plane example in Section 10."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd


def direction(u, v):
    d = [x-y for x, y in zip(u, v)]
    k = gcd(*d)
    if next(z for z in d if z) < 0:
        k = -k
    return tuple(z // k for z in d)


def count():
    scales = (-16, -8, -2, -1, 1, 2, 4, 8, 16)
    lines = [(a, 1-a, i) for a in (0, 1) for i in (0, 1)]
    s = {(x*a, x*b, x*c) for a, b, c in lines for x in scales}
    ratios = Counter(Fraction(x, y) for x in scales for y in scales)
    dirs = Counter(direction(u, v) for u, v in combinations(sorted(s), 2))
    levels = {a+b for a, b, _ in s}
    if (len(s) != 36 or levels != set(scales) or min(ratios.values()) < 2
            or min(dirs.values()) < 2 or sum(dirs.values()) != 630):
        raise ValueError("Two-plane count")
    print(f"{len(s)} points, {len(levels)} levels, {len(dirs)} directions.")
    print(f"Fewest pairs in one direction: {min(dirs.values())}.")


if __name__ == "__main__":
    count()
