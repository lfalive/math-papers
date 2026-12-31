"""Recount the displayed witnesses by segmented sieving on the CPU.

The independent counts at single targets do not certify minimality over a band.
Use HighRows.py and TripleRows.py for exhaustive counts.
"""
import gzip
import json
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
W = 1 << 26
OLD = [
    (34, 411517, 34123193042),
    (35, 400018, 68202628744),
    (36, 388917, 137067603158),
    (37, 378586, 274448651258),
    (38, 368808, 547079558966),
    (39, 359521, 1098261653348),
    (40, 350641, 2176819185026),
    (41, 342109, 4379749184852),
]


def require(ok, *message):
    if not ok:
        raise ValueError(message)


def small(n):
    sieve = bytearray([1])*(n+1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(3, n+1, 2) if sieve[p]]


def odds(lo, width, primes):
    require(lo % 2 == 1 and width % 2 == 0)
    n = width//2
    sieve = bytearray([1])*n
    if lo == 1:
        sieve[0] = 0
    for p in primes:
        if p*p >= lo+width:
            break
        q = max(p*p, lo+(-lo) % p)
        if q % 2 == 0:
            q += p
        start = (q-lo)//2
        if start < n:
            sieve[start::p] = bytes((n-1-start)//p+1)
    return sieve


def pairs(a, b):
    require(len(a) == len(b))
    b.reverse()
    step = 1 << 20
    result = 0
    for i in range(0, len(a), step):
        x = int.from_bytes(a[i:i+step], "little")
        y = int.from_bytes(b[i:i+step], "little")
        result += (x & y).bit_count()
    return result


def inspect(rows, slabs):
    width = W*slabs
    primes = small(isqrt(max(w for k, v, w in rows)))
    a = odds(1, width, primes)
    counts = [a[j:j+W//2].count(1) for j in range(0, width//2, W//2)]
    require(counts[:2] == [3957808, 3645744], counts)
    print("Odd prime counts", *counts, flush=True)
    for k, value, target in rows:
        require(2**k <= target < 2**(k+1), target)
        b = odds(target-width+1, width, primes)
        result = pairs(a, b)
        require(result == value, k, target, result, value)
        print(k, target, result, flush=True)


if __name__ == "__main__":
    inspect(OLD, 2)
    if len(sys.argv) > 1:
        with gzip.open(sys.argv[1], "rt", encoding="ascii") as f:
            raw = json.load(f)
        require(raw["band"] == 42 and raw["length"] == W)
        v, target = min((r[1], r[2]) for r in raw["blocks"])
        inspect([(42, v, target)], 3)
