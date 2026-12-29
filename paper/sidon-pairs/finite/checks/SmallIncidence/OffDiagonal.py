"""Cubic off-origin bounds for pure and mixed endpoint distributions."""
from MixedRows import ge, np, api, time, SOURCE
import math


def off_source(length, bound):
    raw=SOURCE(length,bound)
    src=b"if constexpr (NN==4*BOUND)y=value*x;"
    assert raw.count(src)==1
    return raw.replace(src,b"if (js[row]%3 || (tid%NN)%3==(js[row]-1)%3)y=value*x;")


def verify(k):
    n=1<<k
    pr=ge.primebits(n)
    pr[1]=0
    labels=np.arange(n//2,n,dtype=np.uint32)
    ge.source=off_source
    try:
        engine=ge.Run(1<<20,n//4,48,pr)
    finally:
        ge.source=SOURCE
    caps=[[0]*4,[0]*4]
    start=time.perf_counter()
    with engine as run:
        for pos in range(0,len(labels),run.bs):
            js=labels[pos:pos+run.bs]
            lengths,en,peak,cubes,_=run.run(js)
            for j,l,e,g,d in zip(js,lengths,en,peak,cubes):
                mix=int(int(j)%3==0)
                l,e,g,d=map(int,(l,e,g,d))
                if mix:
                    assert l%2==0 and e%6==0 and d%8==0
                    l,e,g,d=l//2,e//6,(g+1)//2,d//8
                assert l>=714 and l<20000
                ratios=[(10**9*e,l**4),(10**15*d,l**6),(10**15*(d-l**3),l**6),(10**9*g,l**2)]
                vals=[(a+b-1)//b for a,b in ratios]
                caps[mix]=list(map(max,caps[mix],vals))
            if pos%(run.bs*1024)==0:print(k,pos,caps,round(time.perf_counter()-start,2),flush=True)
    assert max(line[2] for line in caps) <= {16:7944,17:1953,18:479}[k]*1000
    print('RESULT',k,caps,round(time.perf_counter()-start,2),flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    assert all(ge.P % q for q in range(2,math.isqrt(ge.P)+1))
    assert pow(ge.G,(ge.P-1)//2,ge.P)==ge.P-1
    ge.initialize()
    try:
        for k in (16,17,18):
            verify(k)
    finally:
        api(ge.cuda.cuDevicePrimaryCtxRelease_v2,0)
