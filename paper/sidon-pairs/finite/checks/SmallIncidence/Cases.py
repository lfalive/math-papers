"""Cross-check Theorem S7 using labelled classes, concrete orientations and exact counts.

This checks the reductions modulo three and the coverage calculation. It does
not estimate any prime row or replace the rational certificate check.
"""
from itertools import product, permutations
from math import comb
from collections import Counter
from fractions import Fraction as Q

from Residues import directions, signs
from Verify import RULE, cases, size

END = ((1, 1), (2, 2), (1, 2))
TOTAL = tuple(sum(t) % 3 for t in END)
PERCENT = (9999662279, 9960207747, 9539535893,
           9999824691, 9988096210, 9797364716,
           9999992113, 9999489683, 9989233653)


def two(i, j):
    sums = {(x+y) % 3 for x, y in product(END[i], END[j])}
    a = int(any((TOTAL[i]+y) % 3 == 0 for y in END[j]))
    b = int(any((TOTAL[j]+x) % 3 == 0 for x in END[i]))
    m = int(2*(TOTAL[i]+TOTAL[j]) % 3 in sums)
    if i == j == 2:
        assert sums == {0, 1, 2} and m == 1 and a+b == 0
    elif i == j:
        assert sums == {TOTAL[i]} and m == 1 and a+b == 2
    elif 2 in (i, j):
        assert sums == {0, TOTAL[min(i, j)]} and m == 0 and a+b == 1
    else:
        assert sums == {0} and m == 1 and a+b == 0
    # At a shared old endpoint a pure incoming type cannot contribute
    # both a pure and a mixed goal. For two mixed rows the two pure
    # goals cannot both occur.
    for y in END[j]:
        possible = {(x+y) % 3 for x in END[i]}
        assert i == 2 or len(possible) == 1
        assert i != j or i != 2 or not {1, 2} <= possible


def three(row):
    count = 0
    for perm in permutations(range(3)):
        i, j, k = perm
        if j > k:
            continue
        for x, y, z in product(END[row[i]], END[row[j]], END[row[k]]):
            count += int(2*x % 3 == (y+z) % 3)
            count += int((2*x+y) % 3 == (TOTAL[row[i]]+z) % 3)
    assert count == 48*directions(row)


def four(row):
    groups = {}
    for a, b, c in ((1, 2, 3), (2, 1, 3), (3, 1, 2)):
        for use in product((1, -1), repeat=4):
            x = [END[t][int(s == -1)] for t, s in zip(row, use)]
            if (x[0]+x[a]-x[b]-x[c]) % 3:
                continue
            # Coefficients of the centred variables, and coefficients
            # of the four targets in twice the constant term.
            part = tuple(1 if j in (0, a) else -1 for j in range(4))
            key = tuple(t*s*use[0] for t, s in zip(part, use))
            shift = tuple(t*use[0] for t in part)
            groups.setdefault(key, []).append(shift)
    n = sum(map(len, groups.values()))
    assert n == 48*directions(row)
    if not n:
        assert signs(row) == (0, 0, 0, 0)
        return
    equal = Q(0)
    count = 0
    # With distinct labels there can be at most one vanishing partition.
    # The four concrete choices below realize each case, independently of
    # the residue constraints. Only their equality pattern is used.
    for labels in ((1, 2, 4, 8), (1, 4, 2, 3), (1, 2, 4, 3), (1, 2, 3, 4)):
        pairs = []
        for shifts in groups.values():
            h = Counter(sum(x*y for x, y in zip(s, labels)) for s in shifts)
            pairs.append((sum(t*t for t in h.values()), len(shifts)))
        count = max(count, sum(t for t, _ in pairs))
        equal = max(equal, sum(Q(t, m) for t, m in pairs)/n)
    common = sum(len(g)**2 for g in groups.values())
    flipped = sum(len(v)*len(w) for p, v in groups.items() for q, w in groups.items()
                  if abs(sum(x*y for x, y in zip(p, q))) == 2)
    assert (equal, count, common, Q(flipped, 4)) == signs(row)


def coverage(k, n, target):
    N = 1 << k
    lengths = Counter(x % 3 for x in range(N, 2*N, 2))
    bins = Counter()
    for r in range(n+1):
        for s in range(n+1-r):
            z = n-r-s
            bins[max(r, s), min(r, s), z] += (
                comb(lengths[1], r)*comb(lengths[2], s)*comb(lengths[0], z))
    assert all(size(k, p) == value for p, value in bins.items())
    assert sum(bins.values()) == comb(N//2, n)
    chosen = set(cases(k, n))
    if (k, n) == (17, 13):
        chosen.add((12, 1, 0))
    assert sum(bins[p] for p in chosen)*10**10//sum(bins.values()) == target
    print(k, n, len(chosen), len(bins), target)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for i, j in product(range(3), repeat=2):
        two(i, j)
    for r in product(range(3), repeat=3):
        three(r)
    for r in product(range(3), repeat=4):
        four(r)
    assert len(RULE) == len(PERCENT)
    for (k, n), target in zip(RULE, PERCENT):
        coverage(k, n, target)
    print("Checked 117 ordered type assignments and nine exact coverage fractions.")
