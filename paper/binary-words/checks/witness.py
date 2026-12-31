"""Recompute all the finite row witnesses, using only Python's standard library.
An index i denotes 2*i+1.  Bit t of the aggregate covers the sum 2*t+2.
The Python sieve is independent of the Lean generator and verifies the short
lists in the source files. Use --choose to reproduce the lists themselves.
"""
import argparse
import ast
import math
from pathlib import Path
import random
import re
import time

HERE = Path(__file__).resolve().parent


def prime_mask(n):
    a = bytearray([1])*n
    a[0] = 0
    for d in range(3, math.isqrt(2*n-1)+1, 2):
        if a[d//2]:
            i = d*d//2
            a[i::d] = bytes(1+(n-1-i)//d)
    return sum(int.from_bytes(a[j::8], 'little') << j for j in range(8))


def mask(k, h):
    m = prime_mask(1<<k)
    for word in range(1<<h):
        found = 0
        for j in range(k-h):
            period = 1 << (h+j)
            v = (1 << (1<<j))-1
            for r in range(k-h-j):
                v |= v << (period << r)
            found |= v << (word << j)
        m &= found
    return m


def choose(k, m):
    n = 1<<k
    bits = m.to_bytes(n//8, 'little')

    def ok(x):
        return (bits[x//8]>>(x%8)) & 1

    rng = random.Random(20270101+k)
    rows = ((1<<(n//2))-1) << (n//2-1)
    picks = []
    many = True
    for _ in range(3000):
        if not rows:
            return picks
        for _ in range(100000):
            i = rng.randrange(n//8, n//4)
            if ok(i) and (many or ok(rows.bit_length()-1-i)):
                break
        else:
            raise RuntimeError(('no candidate', rows.bit_length()))
        remaining = rows & ~(m<<i)
        if remaining < rows:
            rows = remaining
            picks.append(i)
            if len(picks)%16 == 0:
                many = rows.bit_count() > 50
        else:
            many = rows.bit_count() > 50
    raise RuntimeError('incomplete')


def check(k, regenerate):
    start = time.perf_counter()
    name = 'WdBase' if k < 24 else 'WdRow'+str(k)
    text = (HERE/(name+'.lean')).read_text(encoding='utf-8')
    line = re.search(r'^def picks'+str(k)+r' : List ℕ := (\[.*\])$', text, re.M)
    if line is None:
        raise ValueError('missing index list')
    picks = ast.literal_eval(line[1])
    n = 1<<k
    h = k.bit_length()-2
    m = mask(k,h)
    if regenerate and choose(k,m) != picks:
        raise ValueError('different index list')
    result = 0
    for i in picks:
        if not (n//4 <= 2*i+1 < n//2 and (m>>i)&1):
            raise ValueError((k,i))
        result |= m << i
    wanted = ((1<<(n//2))-1) << (n//2-1)
    if result & wanted != wanted:
        raise ValueError((k,'missed', (wanted & ~result).bit_count()))
    print(k, 'words', 1<<h, 'shifts', len(picks), 'evens', n//2,
          'seconds', round(time.perf_counter()-start,2), flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--start', type=int, default=20)
    ap.add_argument('--through', type=int, default=27)
    ap.add_argument('--choose', action='store_true')
    a = ap.parse_args()
    if not 20 <= a.start <= a.through:
        raise ValueError('band range')
    for k in range(a.start,a.through+1):
        check(k, a.choose)
