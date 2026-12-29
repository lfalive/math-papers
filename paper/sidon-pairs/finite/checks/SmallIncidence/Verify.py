"""Replay signed integer dual certificates for all claimed compositions.
Only the Python standard library is needed. Run without -O.
"""
from pathlib import Path
from math import comb
import json

from Residues import Q, inputs, profiles, build
from Check import check

BASE = Path(__file__).resolve().parent / "Witness"
# All a<=m, then (in succession) lower bounds for b when a=m+1,m+2,...
RULE = {
    (16,10): (9,),
    (16,11): (7,1,2),
    (16,12): (6,2,3),
    (17,13): (11,),
    (17,14): (9,1,2),
    (17,15): (7,1,2,4),
    (18,16): (14,1),
    (18,17): (13,2),
    (18,18): (11,1,3,4),
}
FLOOR=Q(1,10000)


def cases(k,n):
    m,*lo=RULE[k,n]
    return [(a,b,c) for a,b,c in profiles(n) if
            a<=m or (a-m<=len(lo) and b>=lo[a-m-1])]


def base_data(k,n):
    return list(map(max,zip(*(inputs(k,p)[8:] for p in cases(k,n)))))


def size(k,p):
    a,b,c=p
    N=1<<k
    # Number of multiples of 3 among even labels in the band.
    z=(N-1)//3-(N//2-1)//3
    r=(N//2-z)//2
    t=N//2-z-r
    x=comb(r,a)*comb(t,b)
    if a!=b:x+=comb(r,b)*comb(t,a)
    return x*comb(z,c)


def verify(k,n):
    ps=cases(k,n)
    rest=base_data(k,n)
    path=BASE/f"band-{k}-{n}.json"
    groups=json.loads(path.read_text(encoding="ascii"))
    result={}
    extra=0
    for labels,local,cert in groups:
        assert labels and isinstance(local,bool)
        assert all(type(v) is int for v in cert)
        extra+=int(local)
        for p0 in labels:
            p=tuple(p0)
            assert p in ps and p not in result
            data=inputs(k,p)
            if local:
                s=build(k,n,data,p)
            else:
                assert all(x<=y for x,y in zip(data[8:],rest))
                s=build(k,n,data[:8]+rest)
            result[p]=check(s,cert)
            assert result[p]>=FLOOR,(k,p,float(result[p]))
    assert set(ps)==set(result)
    if (k,n)==(17,13):
        # The extra opposite-colour row, using the 12-row estimate in Deletion.md.
        p=(12,1,0)
        assert p not in result
        result[p]=Q(2463670,10**9)*Q(1278-24*23,1278)
        assert result[p]>=FLOOR
        ps.append(p)
    all_p=list(profiles(n))
    all_count=comb(1<<(k-1),n)
    assert sum(size(k,p) for p in all_p)==all_count
    chosen=sum(size(k,p) for p in ps)
    print(k,n,len(ps),len(all_p),len(groups),extra,
          int(min(result.values())*10**9),chosen*10**10//all_count,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for band,count in RULE:
        verify(band,count)
