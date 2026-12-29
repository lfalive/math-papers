"""Construct one sliding family of prime pairs using a deterministic search."""
from bisect import bisect_left
from collections import deque
from math import isqrt
from random import Random
from time import perf_counter


def sieve(n):
    s=bytearray(b'\x01')*n
    s[:2]=b'\x00\x00'
    for p in range(2,isqrt(n-1)+1):
        if s[p]:
            s[p*p::p]=bytes((n-1-p*p)//p+1)
    return s


def generate(lo,hi,step,width,seed=12345,cap_limit=32768):
    rng=Random(seed)
    tick=perf_counter()
    prime=sieve(hi+2*step*width)
    small=[p for p in range(1025,hi//2,2) if prime[p]]
    active=deque()
    sums=set()
    trials=0
    maximum=0
    bad=0
    for claim,n in enumerate(range(lo,hi,2*step)):
        if len(active)>=2*width:
            for _ in range(2):
                x=active.popleft()
                sums.remove(2*x)
                for y in active:sums.remove(x+y)
        assert n not in sums
        cap=min(cap_limit,1<<(n.bit_length()-2))
        m=bisect_left(small,cap)
        start=rng.randrange(m)
        count=0
        for t in range(m):
            p=small[(t+start)%m]
            q=n-p
            if not prime[q]:continue
            count+=1
            add=[2*p,2*q]
            for x in active:
                add.append(x+p)
                add.append(x+q)
            if not sums.isdisjoint(add):continue
            if any(n<=v<=n+2*step*(width-1) and (v-n)%(2*step)==0 for v in add):continue
            if len(set(add))<len(add):continue
            active.extend([p,q])
            sums.update(add)
            sums.add(n)
            maximum=max(maximum,count)
            trials+=count
            yield p
            break
        else:
            raise ValueError((n,count,claim,round(perf_counter()-tick,2)))
        if claim and claim%32768==0:
            print(claim,width,round(trials/claim,2),maximum,round(perf_counter()-tick,2),flush=True)
    print('finished',lo,hi,step,width,round(trials/(claim+1),2),maximum,
          round(perf_counter()-tick,2),flush=True)
