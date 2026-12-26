"""Audit the neighbourhood enumeration by direct subset expansion.

Instead of splitting off the component containing the distinguished vertex,
list every unmarked union of paths and even cycles. Mark each possible vertex
and compute both probability distributions by one Boolean subset sum.
Only the comparison step reads VerifyPairs16's component calculations.
"""
from collections import Counter
from fractions import Fraction
from math import comb
from VerifyPairs16 import neighbourhoods

if not __debug__:
    raise RuntimeError("Run without -O")


def unions(n, least=(1, False)):
    """Multisets of unmarked components, with order n in total."""
    if not n:
        yield ()
    for k in range(1, n+1):
        for cycle in (False, True):
            if (k, cycle) < least or (cycle and (k < 4 or k % 2)):
                continue
            for tail in unions(n-k, (k, cycle)):
                yield ((k, cycle),) + tail


def marks(d):
    for shape in unions(d+1):
        edges = []
        marked = []
        start = 0
        for s, (order, cycle) in enumerate(shape):
            edges.extend((j-1, j) for j in range(start+1, start+order))
            if cycle:
                edges.append((start, start+order-1))
            if s == 0 or shape[s-1] != shape[s]:
                # Reflections identify opposite choices in a path.
                count = 1 if cycle else (order+1)//2
                marked.extend(range(start, start+count))
            start += order
        for root in marked:
            def rename(x):
                return d if x == root else root if x == d else x

            yield tuple((rename(u), rename(v)) for u, v in edges)


def patterns(d):
    pnum, pden, common = 277729, 10**6, 54000
    den = pden**d * pnum**(d+1)
    joint = [[pnum**k*pden**(d-k)*common**e*pnum**(d+1-e)
              for e in range(d+2)] for k in range(d+1)]

    def transform(c):
        out = tuple(Fraction(sum(c[k]*(-1)**(k-j)*comb(k, j)
                                 for k in range(j, d+1)), den)
                    for j in range(d+1))
        assert all(x >= 0 for x in out) and sum(out) == 1
        return out

    for edges in marks(d):
        inside, incident = [], 0
        for u, v in edges:
            if d in (u, v):
                incident |= 1 << min(u, v)
            else:
                inside.append((1 << u) | (1 << v))
        j = incident.bit_count()
        if d in (5, 6) and j == 0:
            continue
        first = [0]*(d+1)
        second = [0]*(d+1)
        for mask in range(1 << d):
            k = mask.bit_count()
            e = sum((mask & pair) == pair for pair in inside)
            first[k] += joint[k][e]
            second[k] += joint[k][e+(mask & incident).bit_count()]
        yield j, len(inside), transform(first), transform(second)


if __name__ == "__main__":
    for d in range(5, 12):
        direct = Counter(patterns(d))
        expected = Counter(row for row in neighbourhoods(d)
                           if d > 6 or row[0] != 0)
        assert direct.keys() == expected.keys()
        print(f"d={d}: {direct.total()} marked graph types, "
              f"{expected.total()} component rows, {len(direct)} distinct tests")
    print("Both distributions agree exactly for all neighbourhoods.")
