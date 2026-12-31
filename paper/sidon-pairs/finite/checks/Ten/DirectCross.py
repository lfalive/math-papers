"""Verify band-16 mixed and opposite-colour extrema by direct enumeration.

The full bounds require MixedRanks.py and CrossTail.py. These independent
checks use no GPU, external packages or saved tables.
"""
from collections import Counter
from functools import lru_cache

from Direct import N, M, SMALL, P, ceil_ratio


@lru_cache(None)
def row(n, kind=None):
    assert N <= n < 2*N and n % 2 == 0
    assert kind in (None, 1, 2, 4, 5)
    pairs = [(x, n-x) for x in SMALL if P[n-x]]
    pts = {y for ab in pairs for y in ab}
    assert len(pts) == 2 * len(pairs)
    if kind in (4, 5):
        assert n % 3 == 0
        pts = {y for y in pts if y % 3 == kind-3}
        assert len(pts) == len(pairs)
    elif kind:
        assert n % 3 == kind
        assert all(y % 3 == 3-kind for y in pts)
    return pts


@lru_cache(None)
def ranks(i, j):
    a = row(i)
    b = row(j)
    assert i != j and (i % 3 != j % 3 or i % 3 == 0)
    den = len(a)*len(b)
    mid = sum((i+j)//2-x in b for x in a)
    assert mid % 2 == 0
    base = (len(a & b) + mid//2
            + sum(3*x-i in b for x in a)
            + sum(3*y-j in a for y in b))
    hist = Counter(x+y for x in a for y in b if x != y)
    cut = (90 if j % 3 else 48)*den//(1000*M)
    extra = sorted((max(count, cut) for s, count in hist.items()
                    if N <= s < 2*N and s not in (i, j)), reverse=True)
    assert len(extra) >= 11
    return [ceil_ratio(1000*M*(base + sum(extra[:h])), den) for h in range(12)]


@lru_cache(None)
def tails(r, q, i, j):
    assert i != j
    a = row(i, r)
    b = row(j, q)
    den = len(a)*len(b)
    cut = 85*den//10**6
    hist = Counter(2*x+y for x in a for y in b)
    assert sum(hist.values()) == den
    tail = sum(max(v-cut, 0) for v in hist.values())
    moment = sum(v*max(v-cut, 0) for v in hist.values())
    return ceil_ratio(10**6*tail, den*M), ceil_ratio(10**12*moment, den**2*M)


def check():
    counts = [2*sum(P[n-x] for x in SMALL)
              for n in range(N, 2*N, 2) if n % 3 == 0]
    assert (len(counts), min(counts), max(counts)) == (10923, 1492, 3192)
    print("Mixed row lengths", len(counts), min(counts), max(counts))
    for (r, q), (values, witnesses) in RANKS.items():
        assert len(values) == len(witnesses) == 12
        for h, (i, j) in enumerate(witnesses):
            assert i % 3 == r and j % 3 == q
            assert ranks(i, j)[h] == values[h]
        print("Ranks", r, q, *values)
    for r, q, k, cap, i, j in TAILS:
        assert tails(r, q, i, j)[k] == cap
        print("Tail", r, q, k, cap, i, j)


RANKS = {
    (1, 2): ([147, 439, 624, 825, 1007, 1192, 1354, 1516, 1677, 1848, 2010, 2172],
             [(128302, 129758), (128302, 129758), (127048, 124892), (127048, 124892), (113524, 114704), (113524, 114704), (113524, 114704), (113524, 114704), (113524, 114704), (125068, 123752), (125068, 123752), (125068, 123752)]),
    (1, 0): ([212, 315, 427, 515, 607, 696, 793, 874, 967, 1058, 1148, 1235],
             [(127612, 128382), (110272, 111042), (110272, 111042), (110002, 108462), (99772, 97392), (79642, 81882), (79642, 81882), (79642, 81882), (104308, 106518), (104308, 106518), (104308, 106518), (104308, 106518)]),
    (2, 0): ([214, 313, 423, 522, 626, 710, 797, 883, 968, 1054, 1144, 1231],
             [(125222, 124452), (109322, 108552), (93218, 92448), (93218, 92448), (84362, 84852), (93218, 92448), (93218, 92448), (93218, 92448), (93218, 92448), (115592, 114162), (115592, 114162), (115592, 114162)]),
    (0, 0): ([248, 366, 449, 542, 625, 718, 798, 882, 965, 1048, 1125, 1202],
             [(82554, 87174), (73272, 77892), (129996, 130836), (107358, 111978), (100962, 103242), (97392, 98232), (97392, 98232), (111054, 111714), (111054, 111714), (111054, 111714), (111054, 111714), (111054, 111714)]),
}
TAILS = [
    (1, 2, 0, 21, 65608, 67724),
    (1, 2, 1, 2284, 65608, 67724),
    (2, 1, 0, 19, 65624, 65578),
    (2, 1, 1, 2084, 66236, 67582),
    (1, 4, 0, 20, 65608, 65766),
    (1, 4, 1, 2185, 65608, 65904),
    (2, 4, 0, 19, 65624, 66642),
    (2, 4, 1, 2074, 65768, 68664),
    (4, 1, 0, 20, 65616, 67582),
    (4, 1, 1, 2202, 65616, 67582),
    (4, 2, 0, 21, 65592, 67274),
    (4, 2, 1, 2249, 65592, 67274),
    (4, 4, 0, 19, 65652, 66894),
    (4, 4, 1, 2012, 65652, 66894),
    (4, 5, 0, 18, 65592, 66636),
    (4, 5, 1, 1974, 65652, 66036),
]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()
