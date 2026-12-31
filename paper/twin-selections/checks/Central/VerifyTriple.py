"""Recheck block coverage, low prime indicators and selected witnesses on a CPU.
Only a full dyadic band receives a full-band lower bound. This is a cross-check,
not a substitute for rerunning the NTT to verify the minima within each block.
"""
import argparse
import gzip
import hashlib
import json
import math
from pathlib import Path
import sys
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from HighVerify import check, trial, interval, W


def inspect(raw, samples=3, partial=False):
    it, k = raw['blocks'], raw['band']
    P = 469762049
    check(34 <= k <= 48 and raw['length'] == W and raw['modulus'] == P and it)
    check(all(P % j for j in range(2, math.isqrt(P)+1)))
    check(pow(3,(P-1)//2,P) == P-1 and pow(3,P-1,P) == 1 and (P-1) % W == 0)
    files = ['TripleRows.py', 'TripleRows.cu', 'HighRows.py', 'HighRows.cu',
             'GoldEnergy.py', 'GoldEnergy.cu']
    check(raw['checksums'] == {f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                               for f in files}, 'source hash mismatch')
    start, end = (1<<k)//W-1, (1<<(k+1))//W
    check(0 < len(it) <= end-start and (partial or len(it) == end-start), 'coverage')
    bound = (start+len(it))*W
    pr = np.flatnonzero(trial(math.isqrt(bound)))[1:].tolist()
    a = interval(1,3*W,pr)
    def sizes(x):
        return [int(x.sum()),int(x[::2].sum())]
    low = [sizes(x) for x in np.split(a,3)]
    limit = int(a.sum())
    check(low == raw['low'] and limit < P and limit*(W//2) < (1<<64))
    for i,(t,v,w,c,e) in enumerate(it):
        check(t == start+i and t*W < w <= (t+1)*W and w%2 == 0, t)
        check(0 < v <= limit and 0 < c <= W//2 and 0 <= e <= c and
              max(e,c-e) <= W//4, t)
    best = min(range(len(it)),key=lambda i: it[i][1:3])
    print('low', low, 'covered', len(it), 'of', end-start, flush=True)
    indexes = {best}
    check(0 <= samples <= len(it))
    if samples:
        indexes.update(i*(len(it)-1)//max(1,samples-1) for i in range(samples))
    for i in sorted(indexes):
        t,v,w,c,e = it[i]
        x = interval(w-3*W+1,3*W,pr)
        check(int((a*x[::-1]).sum()) == v, 'witness count', i)
        check(sizes(interval(t*W+1,W,pr)) == [c,e], 'high block', i)
        print('CPU', *it[i], flush=True)
    t,v,w,c,e = it[best]
    print('all even integers from', start*W+2, 'through', bound, 'lower bound',v,
          'at', w, 'full band', len(it)==end-start,
          'inside band', (1<<k)<=w<(1<<(k+1)), flush=True)
    return it[best]


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',type=Path)
    ap.add_argument('--samples',type=int,default=3,
                    help='evenly spaced blocks to recount in addition to the global minimum')
    ap.add_argument('--partial',action='store_true')
    a = ap.parse_args()
    data = a.input.read_bytes()
    if data.startswith(b'\x1f\x8b'):
        data = gzip.decompress(data)
    inspect(json.loads(data), a.samples, a.partial)
