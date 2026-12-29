"""Exact finite tests for the local factors. Python 3.10+, standard library."""
from fractions import Fraction as F
from math import gcd, lcm, prod


def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n%p == 0:
            out[p] = out.get(p,0)+1
            n //= p
        p += 1
    if n>1:
        out[n] = 1
    return out


def characters(r):
    ps = factors(r)
    e = ps.pop(2,0)
    if e not in (0,2,3) or any(k!=1 for k in ps.values()):
        return
    signs = (0,1) if e==3 else (0,)
    for j in signs:
        def value(x):
            if gcd(x,r)>1:
                return 0
            a = 1
            if e==2 or j:
                a *= (-1)**(((x-1)//2)%2)
            if e==3:
                a *= (-1)**(((x*x-1)//8)%2)
            for p in ps:
                a *= 1 if pow(x,(p-1)//2,p)==1 else -1
            return a
        yield e,tuple(ps),value


def ratio(h,e,ps,parity):
    if h%(1<<e)==0:
        s2 = 1
    elif h%(1<<e)==1<<(e-1):
        s2 = -1
    else:
        s2 = 0
    return s2*parity*prod(F(-1,p-2) for p in ps if h%p)


def check_one(r,e,ps,chi):
    base = lcm(2,r)
    W = 3*base
    units = [v for v in range(W) if gcd(v,W)==1]
    ch = [chi(v) for v in range(W)]
    parity = chi(-1)
    counts,products,single = ([0]*W for j in range(3))
    for v in units:
        for u in units:
            a = (v+u)%W
            counts[a] += 1
            products[a] += ch[v]*ch[u]
            single[a] += ch[v]
    tests = 0
    for d in range(2,W+1,2):
        if W%d:
            continue
        weights = []
        for a in range(0,d,2):
            n = sum(counts[a::d])
            assert n>0
            w = sum(products[a::d])
            val = ratio(a,e,ps,parity) if d%r==0 else F(0)
            assert w==n*val
            if d==W:
                check = prod(p**(k-1)*(p-2+(a%p==0)) for p,k in factors(W).items())
                assert n==check
                expected = 0 if e else prod(F(-1,p-2) if a%p else F(0) for p in ps)*chi(a)
                assert single[a]==n*expected
            tests += 1
            weights.append(n)
        assert sum(weights)==len(units)**2
    vals=[F(products[a],counts[a]) for a in range(0,W,2)]
    reversal = F(1) if e else F(1,min(ps)-2)
    assert max(-parity*u for u in vals)==reversal
    assert max(parity*u for u in vals)==1
    return tests


def numerical_margins():
    # These comparisons use the printed finite endpoint bounds as hypotheses.
    lo5,hi5 = F('2.8068'),F('2.81')
    lo6,hi6 = F('3.36'),F('3.369')
    dmin = lo6-hi5-F(1,24)
    dmax = hi6-lo5+F(1,120)
    assert 2*dmax/(3*(lo5-F(1,24))) < F(1,6) < dmin/(hi5+F(1,24))
    assert F(1,120)<F(1,6)*(lo5-F(1,24))
    assert F(1,6)*(hi5+F(1,24))<lo6-F(1,120)
    print("Endpoint comparisons passed.")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    nchar = ntests = 0
    for r in range(3,97):
        for e,ps,chi in characters(r):
            ntests += check_one(r,e,ps,chi)
            nchar += 1
    print(nchar,"primitive characters and",ntests,"class comparisons.")
    numerical_margins()
