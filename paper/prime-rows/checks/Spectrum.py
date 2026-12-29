"""Independent finite identities and rational bounds for both constants.

Python 3.10+. Run without -O, from any directory. Standard library only.
"""
from fractions import Fraction as F
from math import gcd, lcm, prod


def primes(N):
    table = bytearray([1]) * (N+1)
    for p in range(2, N+1):
        if table[p]:
            table[p*p::p] = b"\0" * len(table[p*p::p])
            yield p


def factors(n):
    return tuple(p for p in primes(n) if n % p == 0)


def squarefree(n):
    return [v for v in range(1, n+1) if prod(factors(v)) == v]


def phi(v):
    return prod(p-1 for p in factors(v))


def check_decomposition():
    checks = 0
    for L in (2, 3, 7, 18, 47, 100):
        indices = squarefree(L)
        mods = {v: factors(v) for v in indices}
        weights = {
            c: prod(F(p,(p-1)**3) for p in mods[c]) * sum(
                F(1,phi(t)**3) for t in indices if t*c<=L and gcd(t,c)==1)
            for c in indices
        }
        for k in range(0, 130, 2):
            kernel = sum(F(prod(p*(k%p==0)-1 for p in mods[t]),phi(t)**2)
                         for t in indices)
            expansion = sum(weight*prod((p-1)*(k%p==0)-1 for p in mods[c])
                            for c,weight in weights.items())
            assert expansion == kernel
            checks += 1
    return checks


def check_interpolation(J, Z):
    small = list(primes(J))
    R = prod(small)
    cutoff = 2*Z
    outer = [t for t in squarefree(cutoff) if gcd(t,R)==1 and phi(t)<=Z]
    inner = [f for f in range(1,R+1) if R%f==0]
    tiny = list(primes(Z+1))
    periods = {p:p for p in tiny}
    for p in tiny:
        while 2*periods[p]<=2*Z:
            periods[p] *= 2
    period = lcm(R,*outer,*periods.values())
    C = prod(1+F(1,(p-1)**3) for p in small)

    def localz(p):
        return p*p-3*p+3 if p<=J else (p-1)**2

    def z2(v):
        return prod(localz(p) for p in factors(v))

    def h(v):
        return prod(p-1-(p<=J) for p in factors(v))

    def U(v,q):
        return prod(F(1-p*(q%p==0),p-1) for p in factors(v))

    def A(p,n):
        return F(p*(n%p==0)-1,(p-1)**2)

    def admissible(t,f):
        return phi(t)**2*z2(f)<=Z**2

    full = [t for t in outer if admissible(t,R)]
    K = sum(F(1,phi(t)) for t in full)
    assert K>0
    W = sum(F(C*h(t*f),z2(t*f)) for t in outer for f in inner
            if admissible(t,f))
    coeff = {t:[f for f in inner if admissible(t,f)] for t in outer}
    # Direct evaluation, including values at n where x=n-p is a nonunit.
    def initial(n,q):
        def Bprod(f):
            return prod(U(p,q)-A(p,n) if f%p==0 else 1+A(p,n) for p in small)
        terms = {f:Bprod(f) for f in inner}
        return sum(U(t,q)*sum(terms[f] for f in coeff[t]) for t in outer)

    G = [initial(n,1) for n in range(R)]

    def correction(n,q):
        return (W-G[n%R])*sum(U(t,q) for t in full)/K

    delta = {p:[W-initial(n,p)-correction(n,p) for n in range(R)] for p in tiny}
    checks = 0
    for x in sorted({1, R+1 if R<=2 else R-1}):
        norm = cross = fsum = 0
        for q in range(period):
            n = x+q
            value = initial(n,q)
            extra = correction(n,q)
            norm += value**2
            cross += value*extra
            if gcd(q,period)==1:
                assert value+extra==W
            amended = value+extra+sum(delta[p][n%R] for p in tiny
                                      if (q-p)%periods[p]==0)
            if gcd(q,period)==1 or q in tiny:
                assert amended==W
            if gcd(q,R)==1:
                fsum += G[n%R]
            checks += 1
        assert norm == W*period
        assert cross == 0
        assert fsum*R == W*phi(R)*period
    return checks


# A pair (a,b) represents a rational interval [a/S,b/S].
S = 10**16
M = 18
assert 3*S < 3**(2*M+1)


def log_series(n,d):
    # log(n/d) for 1 <= n/d <= 2 via the atanh series.
    assert d<=n<=2*d
    x,y = n-d,n+d
    a,b = x,y
    val = 0
    for j in range(M):
        val += 2*S*a//((2*j+1)*b)
        a *= x*x
        b *= y*y
    return val,val+M+1


LOG2 = log_series(2,1)


def scaled(pair,a=1,b=1):
    assert a>=0 and b>0
    lo,hi = pair
    return a*lo//b,(a*hi+b-1)//b


def add(*pairs):
    return tuple(map(sum,zip(*pairs)))


def log_ratio(n,d=1):
    assert n>=d>0
    k = n.bit_length()-d.bit_length()
    if (d<<k)>n:
        k-=1
    return add(scaled(LOG2,k),log_series(n,d<<k))


def check_constants(N=100000):
    # H_N - log N - 1/N <= Euler's constant <= H_N - log N.
    harmonic = sum(S//k for k in range(1,N+1))
    logN = log_ratio(N)
    gamma = (harmonic-logN[1]-(S+N-1)//N,harmonic+N-logN[0])
    b1 = bi = add(gamma,scaled(LOG2,1,2))
    for p in primes(N):
        L = log_ratio(p)
        b1 = add(b1,scaled(L,1,p*(p-1)),scaled(log_ratio(p,p-1),1,p))
        c = (p-1)**3
        bi = add(bi,scaled(L,1,(p-1)**2),
                 scaled(log_ratio(p*p,p*p-3*p+3),p-2,2*(p-1)**2),
                 scaled(log_ratio(c+1,c),1,2))
    tail = (4*logN[1]+9*S+N-1)//N
    for key,(lo,hi),floor in (("integer",b1,2259),("prime",bi,2845)):
        assert floor*S < 1000*lo <= 1000*(hi+tail) < (floor+1)*S
        print(key,lo,hi+tail,"scale",S)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    print(check_decomposition(),"Ramanujan and character kernel comparisons")
    cases = [(j,z) for j in (1,2,3,5) for z in (4,6,7,8,9) if j<5 or z>=7]
    print(sum(check_interpolation(*case) for case in cases),
          "period entries in",len(cases),"mixed tests")
    check_constants()
