"""Independent row lengths and selected pairs in the band 16 calculation.

No inputs or external libraries. The finite samples do not bound the untested
pairs. The full search uses PairRank.py, DoubleTail.py and SameTail.py.
"""
from collections import Counter
from functools import lru_cache
from math import isqrt

N = 1 << 16
M = 714
SCALE = 10 ** 6


def primes():
    flags = bytearray([1]) * (2 * N)
    for p in range(2, isqrt(2 * N - 1) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((2 * N - 1 - p*p) // p + 1)
    flags[:4] = b"\0" * 4
    return flags


P = primes()
SMALL = [x for x in range(N // 2) if P[x]]


@lru_cache(None)
def row(i):
    assert N <= i < 2 * N and i % 2 == 0 and i % 3
    pairs = [(x, i-x) for x in SMALL if P[i-x]]
    points = {a for pair in pairs for a in pair}
    assert len(points) == 2 * len(pairs)
    assert all((x+i) % 3 == 0 and (i-x) in points for x in points)
    return points


def lengths():
    for r, expected in [(1, (10923, 738, 1660)), (2, (10922, 714, 1604))]:
        counts = [2 * sum(P[i-x] for x in SMALL)
                  for i in range(N, 2*N, 2) if i % 3 == r]
        stats = len(counts), min(counts), max(counts)
        assert stats == expected
        print("row lengths", r, *stats)


def ceil_ratio(a, b):
    return (a+b-1) // b


def rank(i, j, expected):
    a, b = row(i), row(j)
    assert i != j and i % 3 == j % 3
    scale = len(a) * len(b)
    midpoint = sum((i+j)//2-x in b for x in a)
    assert midpoint % 2 == 0
    base = (len(a & b) + midpoint // 2
            + sum(3*x-i in b for x in a)
            + sum(3*y-j in a for y in b))
    hist = Counter(x+y for x in a for y in b if x != y)
    cut = 115 * scale // (1000*M)
    leaders = sorted((max(cut, count) for s, count in hist.items()
                      if N <= s < 2*N and s not in (i, j)), reverse=True)
    assert len(leaders) >= 8
    value = ceil_ratio(1000*M*(base+sum(leaders[:8])), scale)
    assert value == expected
    print("rank", i, j, value)


def tail(d, i, j, expected):
    a, b = row(i), row(j)
    den = len(a) * len(b)
    assert i != j and i % 3 == j % 3
    cut = (155 if d == 1 else 85) * den // SCALE
    hist = Counter(d*x+y for x in a for y in b)
    assert sum(hist.values()) == den
    total = sum(max(0, q-cut) for q in hist.values())
    weighted = sum((q-cut if d == 1 else q) * max(0, q-cut) for q in hist.values())
    assert (total, weighted) == expected
    cap = ceil_ratio(total * SCALE, M * den)
    cap2 = ceil_ratio(weighted * SCALE**2, M * den**2)
    assert cap <= (12 if d == 1 else 21)
    assert cap2 <= (742 if d == 1 else 2278)
    print("tail", d, i, j, cap, cap2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    lengths()
    rank(88612, 90952, 1972)
    rank(90632, 98612, 1948)
    tail(2, 65608, 65596, (11924, 1089908))
    tail(2, 65608, 66256, (11482, 993178))
    tail(2, 65624, 65798, (10849, 962450))
    tail(1, 65578, 65812, (5518, 190078))
    tail(1, 65578, 65788, (5228, 245288))
    tail(1, 65732, 65798, (5590, 191550))
    tail(1, 66398, 68708, (4418, 238050))
