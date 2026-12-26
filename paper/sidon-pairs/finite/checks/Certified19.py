"""Recompute the score histograms, exact row lengths and selected moments.

Python 3.11+ and NumPy.  No CUDA device or original array is needed.
The column w (a weighted Fourier numerator) is an input to this check.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import argparse
import gzip
import json

from PairBoundsRanked import records
from Independent import ntt, primes, MOD
from Mixed17 import BASE, TOP
import numpy as np

HERE = Path(__file__).resolve().parent
N = 2**19


def indicators():
    with gzip.open(HERE / "Scores19.tsv.gz", "rt", encoding="ascii") as file:
        for line in file:
            row = tuple(map(int, line.split()))
            assert len(row) == 7 and min(row) > 0
            yield row


def rank(m, e, g, k, w, z):
    assert 4222 <= m < 20000 and 0 < g < m and m**3 <= k
    a = isqrt(10**12 * (10**6 * (m-g))**3 // m**6)
    loss = (2/F('1.196') + 1/F('1.8')) * a // 6000
    den = 512 * (2*N) * m**3
    v = w * 10**8 + 11 * den
    vals = ((10**6 * e, m**4), (10**12 * k, m**6),
            (10**12 * (k-m**3), m**6), (4*10**12 * z, m**6),
            (v, 100*den), (10000*v-loss*den, 10**6*den))
    score = 0
    for (u, normal), lo, hi in zip(vals, BASE, TOP, strict=True):
        value = 256 * (F(u, normal) - lo) / (hi - lo)
        score = max(score, -(-value.numerator // value.denominator))
    assert 0 <= score <= 256
    return score


def lengths(odd):
    # Indices of odd primes p and q are (p-1)/2 and (q-1)/2.
    # The convolution coefficient at i/2 - 1 counts admissible pairs.
    x = np.zeros(2*N, dtype=np.int64)
    y = x.copy()
    x[:N//4] = odd[:N//4]
    y[:N] = odd
    assert N//4 < MOD and 2*N > len(odd)+N//4-2
    counts = ntt(ntt(x, False)*ntt(y, False) % MOD, True)
    return 2*counts[N//2-1:N-1]


def test_row(odd, row):
    i, m, e, g, k, _, z = row
    center = i//2 - 1
    small = np.flatnonzero(odd[:N//4] & odd[center:center-N//4:-1])
    pts = np.r_[small, center-small]
    assert len(pts) == len(np.unique(pts)) == m
    assert m < MOD and m**4 < 2**63 and len(odd) == N
    # Palindromic row. Squaring computes the difference counts
    # translated by center. No two distinct differences collide.
    poly = np.bincount(pts, minlength=2*N)
    conv = ntt(ntt(poly, False)**2 % MOD, True)
    assert conv[center] == int(conv.max()) == m and conv.sum() == m*m
    assert int(conv @ conv) == e and int((conv*conv) @ conv) == k
    conv[center] = 0
    assert int(conv.max()) == g
    acc = 0
    for bit in range(2):
        subset = pts[(pts % 2) == bit] // 2
        poly = np.bincount(subset, minlength=N)
        spec = ntt(poly, False)
        corr = ntt(spec * np.roll(spec[::-1], 1) % MOD, True)
        assert corr[0] == int(corr.max()) == len(subset)
        assert corr.sum() == len(subset)**2
        acc += int((corr*corr) @ corr)
    assert acc == z


def verify(moments):
    expected = json.loads(records()['scores'])
    prime = primes(N)
    prime[3] = False
    odd = prime[1::2]
    counts = lengths(odd)
    assert counts.size == N//2
    freq = {r: [[0]*257, [0]*257] for r in (1, 2)}
    rows = []
    targets = (i for i in range(N,2*N,2) if i%3)
    for i, row in zip(targets, indicators(), strict=True):
        assert row[0] == i and counts[i//2-N//2] == row[1]
        score = rank(*row[1:])
        freq[i%3][0][score] += 1
        if not (i-3 >= N and prime[i-3]):
            freq[i%3][1][score] += 1
        rows.append(row)
    assert len(rows) == 174763
    for r in freq:
        assert freq[r] == expected[str(r)]
    print("All 174763 lengths and scores checked against four histograms.", flush=True)
    if moments:
        chosen = {rows[0], rows[-1], rows[len(rows)//2]}
        for col in range(1, 7):
            chosen.add(min(rows, key=lambda t: t[col]))
            chosen.add(max(rows, key=lambda t: t[col]))
        for row in sorted(chosen):
            test_row(odd, row)
            print("Moment checks passed at", row[0], flush=True)
        print("Rows tested for e, g, k, z:", len(chosen))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--moments', action='store_true')
    verify(parser.parse_args().moments)
