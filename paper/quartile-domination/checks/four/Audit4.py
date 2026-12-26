"""Independent integer audit of the quartile-four finite sampling profiles."""
from fractions import Fraction
from itertools import product
import json
from math import comb, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Use without -O")


def bits(t, j):
    return (t >> j) & 1


def shapes():
    # Use ordered roots so no graph symmetry is needed in the application.
    for a in range(1, 5):
        b = min(a, 2)
        for n in range(16 + 3*a, 17 + 4*a):
            N = n - b
            if n <= 14 + 4*a:
                yield n, a, (), (N,)
                continue
            for e, w, u, v in product(range(2), range(5), range(b+1), range(b+1)):
                i, j = 4-e-w-u, 4-e-w-v
                if min(i, j) < 0:
                    continue
                extra = not u and not v and (n,e,w) in {
                    (24,1,0), (28,1,0), (28,1,3), (32,1,0), (32,1,3), (32,0,3)}
                if not extra:
                    yield n, a, (2*e,e), (N-2-i-j-w,i,j,w)
                    continue
                # The additional root has degree three. Its neighbours can meet
                # either, both or neither of the old roots.
                for p, q in product(range(2), repeat=2):
                    room = [i-p*(1-q), j-q*(1-p), w-p*q]
                    r = (2*e+4*p, e+4*q, p+2*q)
                    for x, y, z in product(*(range(t+1) for t in room)):
                        for h in range(b+1):
                            d = 3-p-q-h-x-y-z
                            if d >= 0:
                                t = [room[0]-x, room[1]-y, room[2]-z, d, x, y, z]
                                yield n, a, r, (N-3-sum(t), *t)


def swapmask(t):
    return (t & 4) | (bits(t,0) << 1) | bits(t,1)


def transpose(r, sizes, plans, fees):
    renumber = lambda xs: [xs[swapmask(i)] for i in range(len(xs))]
    return (tuple(map(swapmask, [r[1],r[0],*r[2:]])), tuple(renumber(sizes)),
            [(w, swapmask(t), renumber(h)) for w,t,h in plans], renumber(fees))


def verify(n, a, r, sizes, plans, costs, fees):
    b = min(a, 2)
    def cap(d):
        if d <= 1:
            return 0
        if d == 2:
            return a-b
        if d == 3:
            return 2-int(len(r)==3)
        if d == 4 and r:
            return 0
        return 2
    C = sum(s*fee for s,fee in zip(sizes,fees)) + sum(cap(d)*costs[d] for d in range(n))
    W = 0
    assert sum(sizes) == n-b-len(r) and min(sizes) >= 0
    assert len(fees) == len(sizes) == 2**len(r) and min(fees) >= 0 and min(costs) >= 0
    for w,t,h in plans:
        assert w > 0 and 0 <= t < len(sizes) and len(h) == len(sizes)
        assert all(0 <= l <= s for l,s in zip(h,sizes))
        for j,rt in enumerate(r):
            missing = (3 if j==2 else 4) - rt.bit_count() - sum(
                s for i,s in enumerate(sizes) if bits(i,j))
            assert 0 <= missing <= b
            assert bits(t,j) or missing + (rt&t).bit_count() + sum(
                u for i,u in enumerate(h) if bits(i,j)) >= 2
        weight = w * prod(comb(s,u) for s,u in zip(sizes,h))
        W += weight
        C += weight*(b+t.bit_count()+sum(h))
    assert C < W*(8+2*a)

    rows = 0
    for i,ni in enumerate(sizes):
        if not ni:
            continue
        live = [j for j,s in enumerate(sizes) if s]
        lim = [sizes[j]-int(i==j) for j in live]
        lookup = []
        for w,t,h in plans:
            fixed = (i & t).bit_count()
            table = [[(comb(l-u,h[j]), u*comb(l-u,h[j]-1) if h[j] else 0)
                      for u in range(l+1)] for l,j in zip(lim,live)]
            lookup.append((w, fixed, table))
        for v in product(*(range(l+1) for l in lim)):
            d = i.bit_count()+sum(v)
            first = second = 0
            for w,fixed,table in lookup:
                z,o = int(fixed==0), int(fixed==1)
                for u,row in zip(v,table):
                    x,y = row[u]
                    z,o = z*x,o*x+z*y
                first += z*w
                second += o*w
            for degree,pay in ((d,first+second),(d+1,first)):
                if degree < n and cap(degree):
                    assert pay <= costs[degree]+fees[i]
            rows += 1
    return rows, Fraction(W*(8+2*a)-C, W)


def main():
    if not __debug__:
        raise SystemExit("Use without -O")
    pending = set(shapes())
    counts = {}
    raw = 0
    gap = 1
    for line in (HERE/"Profiles4.jsonl").read_text(encoding="ascii").splitlines():
        n, r, sizes, (plans, costs, fees, _) = json.loads(line)
        a, = {a for m,a,t,s in pending if (m,t,s)==(n,tuple(r),tuple(sizes))}
        raw += 1
        profiles = [(tuple(r),tuple(sizes),plans,fees)]
        if r:
            new = transpose(r,sizes,plans,fees)
            if new[:2] != profiles[0][:2]:
                profiles.append(new)
        for rt,ss,pp,ff in profiles:
            pending.remove((n,a,rt,ss))
            rows, delta = verify(n,a,rt,ss,pp,costs,ff)
            x,y = counts.get((n,a,len(rt)), (0,0))
            counts[n,a,len(rt)] = x+1,y+rows
            gap = min(gap,delta)
    assert not pending
    for key in sorted(counts):
        print("n a r", *key, "profiles / row vectors", *counts[key])
    print("source rows",raw,"ordered profiles",sum(x for x,_ in counts.values()),
          "row vectors",sum(y for _,y in counts.values()))
    print("minimum exact slack",gap)


if __name__=="__main__":
    main()
