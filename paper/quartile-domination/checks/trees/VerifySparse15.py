"""Exact arithmetic for overlapping-neighbour labels in Sparse15.md."""
from functools import lru_cache
from fractions import Fraction as F
from math import lcm
from VerifyGirth15 import p, r, K, SCALE, binom, rows

if not __debug__:
    raise RuntimeError("Run without -O")

W = {d: F(w,10**5) for d,w in enumerate(
    [854,2126,3505,4477,4837,4868,4827,4506,4158,3398,3000,2600,2091,1532,811],3)}
H = {d: F(360 if d <= 11 else 265,1000) for d in W}
RATE = F(7,100)
ERROR = F(14,10**6)
assert p == F(57,200) and p+r == 1 and K == 23


@lru_cache(None)
def rule(d, n):
    left = p
    z = []
    for mass in binom(n):
        z.append(min(left/mass,1))
        left -= z[-1]*mass
    assert left == 0
    if n:
        gap = sum(t*(u-v) for t,u,v in zip(binom(n-1),z,z[1:]))
        assert gap > 0
        if gap > H[d]:
            z = [p+(u-p)*H[d]/gap for u in z]
        tau = sum(t*(u-v) for t,u,v in zip(binom(n-1),z,z[1:]))
        assert 0 <= tau <= H[d]
        if n >= 2:
            q = [sum(t*(u-v) for t,u,v in zip(binom(n-2),z[i:],z[i+1:]))
                 for i in (0,1)]
            assert min(q)>=0 and q[1] <= tau and r*q[0]+p*q[1] == tau
    assert 1>=z[0]>=z[-1]>=0 and all(u>=v for u,v in zip(z,z[1:]))
    assert sum(t*u for t,u in zip(binom(n),z)) == p
    return z


def single(u):
    return 1-u, u


def pair(u,v,x):
    # Generating function for the sum, with covariance x.
    a = ((1-u)*(1-v)+x, u+v-2*u*v-2*x, u*v+x)
    assert min(a)>=0 and sum(a)==1
    return a


def mul(a,b):
    z = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j] += x*y
    return tuple(z)


def check_active(alpha, cost):
    mix = [r*x+p*y for x,y in zip(*cost)]
    diff = [x-y for x,y in zip(*cost)]
    E = {d: sum(t*mix[min(j,K)] for j,t in enumerate(binom(d))) for d in range(3,55)}
    L = {d: sum(t*(mix[j]-mix[j+1]) for j,t in enumerate(binom(d-1)))-W[d]/r for d in W}
    T = {d: alpha-sum(t*diff[j] for j,t in enumerate(binom(d)))+W[d]/r for d in W}
    for d in W:
        assert L[d] >= F(85 if d<=11 else 55,1000)
        for n in range(d+1):
            rule(d,n)
    count = 0
    for d in W:
        for h in range(min(d,int(T[d]//min(L.values())))+1):
            ok = [j for j in W if L[d]<=T[j] and L[j]+(h-1)*min(L.values())<=T[d]]
            if h and not ok:
                continue
            cap = max((H[j] for j in ok),default=0)
            limit = min(T[d],h*max((L[j] for j in ok),default=0))
            dev = RATE*(h*L[d]-limit)
            y = d-h
            z = rule(d,y)
            bad = sum(t*(cost[0][k]-z[k]*diff[k]) for k,t in enumerate(binom(y)))
            assert E[d]-bad+dev+F(47,100) >= W[d]
            for a in range(min(h,y)+1):  # effective triangle pairs
                for b in range((h-a)//2+1):  # effective square pairs
                    other = binom(h-a-2*b)
                    for _ in range(b):
                        other = mul(other,pair(p,p,p*r*cap**2))
                    bill = F()
                    for i,q in enumerate(binom(a)):  # hits of the direct labels
                        v = other
                        for j in range(a):
                            v = mul(v,single(p-r*cap if j<i else p+p*cap))
                        for j,w in enumerate(binom(y-a)):
                            t = i+j
                            bill += q*w*sum(m*(cost[0][t+k]-z[t]*diff[t+k])
                                            for k,m in enumerate(v))
                    assert E[d]-bill+dev >= W[d], (d,h,a,b)
                    count += 1
    prices = [p*alpha+E[d]-W.get(d,0) for d in E]
    assert min(prices)>0 and all(x>=y for x,y in zip(prices,prices[1:]))
    total = sum(prices) + 52*ERROR
    print("active cases", count, "sum W", sum(W.values()), "bound", float(total))
    assert total < F(1499491,100000) and count == 1026
    assert total + F(585,1000)*F(17,2000) < 15


def scaled(row):
    den = lcm(*(z.denominator for z in row))
    out = tuple(int(x*den) for x in row)
    assert min(out)>=0 and sum(out)==den
    return den,out


def check_other(I, raw):
    high, low = H[3], H[17]
    alpha = SCALE-I
    # Of the d-c-h direct labels at least six remain during a comparison
    # involving two neighbours if d>=18 and c=0.
    assert F(alpha,SCALE) < F(12*55,1000)
    for f in raw:
        second = [x-2*y+z for x,y,z in zip(f,f[1:],f[2:])]
        assert min(second[1:])>=0 and r*second[0]+6*p*second[1]>=0
        assert all(a>=b>=0 for a,b in zip(f,f[1:]))
    prob = {}
    for i in (0,1):
        signal = p if not i else -r
        for j,tau in enumerate((high,low)):
            prob[i,j] = scaled(single(p+signal*tau))
        for j,(x,y) in enumerate(((high,high),(high,low),(low,low)),2):
            extra = p*r*x*y*(1 if i else 1/r**2)
            prob[i,j] = scaled(pair(p+signal*x,p+signal*y,extra))

    @lru_cache(None)
    def law(i, shape):
        if not any(shape):
            return 1,(1,)
        j = next(j for j,z in enumerate(shape) if z)
        temp = list(shape)
        temp[j] -= 1
        a,b = law(i,tuple(temp))
        c,d = prob[i,j]
        return a*c,mul(b,d)

    @lru_cache(None)
    def hit(i, n):
        if not n:
            return tuple(raw[i])
        f = hit(i,n-1)
        return tuple(143*x+57*y for x,y in zip(f,f[1:]+f[-1:]))

    def uniform(n,c):
        return 143*hit(0,n)[c]+57*hit(1,n)[c]

    def value(i, shape, n, c):
        den, q = law(i,shape)
        row = hit(i,n)
        return sum(x*row[min(j+c,K)] for j,x in enumerate(q)),den

    eps = int(SCALE*ERROR)
    assert eps == SCALE*ERROR
    assert uniform(85,0) <= (uniform(0,K)+200*eps)*200**85
    cases = 0
    for d in range(3,96):
        for c in range(int(d<=17),min(K,d+1)):
            m = d-c
            ref = uniform(m,c)
            den = 200**m
            pressure = alpha*den-hit(0,m)[c]+hit(1,m)[c]
            for u in range(min(m,11)+1):
                for v in range(min(m,11)-u+1):
                    if (85*u+55*v)*SCALE*den>1000*pressure:
                        continue
                    n = m-u-v
                    assert uniform(n,c)*200**(u+v) <= ref + 200*den*SCALE*585//1000
                    for b in range(min(u,v)+1):
                        for a in range((u-b)//2+1):
                            for e in range((v-b)//2+1):
                                shape = (u-b-2*a,v-b-2*e,a,b,e)
                                x,s = value(0,shape,n,c)
                                y,t = value(1,shape,n,c)
                                lhs = (143*x*t+57*y*s)*200**(u+v)
                                rhs = s*t*(ref+200*den*eps)
                                assert lhs <= rhs, (d,c,shape)
                                cases += 1
    print("other cases", cases)
    assert cases == 691186


if __name__ == "__main__":
    I, raw = rows()
    check_active(1-F(I,SCALE),[[F(z,SCALE) for z in row] for row in raw])
    check_other(I,raw)
    gap = max(a-b for row in raw for a,b in zip(row,row[1:]))
    fee = F(3634,100000)
    assert p*r*max(H.values())*gap <= fee*SCALE
    assert F(1499491,100000) + fee*F(7,50) < 15
    print("All arithmetic checks passed.")
