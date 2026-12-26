"""Independent bivariate-polynomial and covariance checks for degree 15."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from ShortAudit import S,P,R,N,p,r,b,polynomial,mixed,pressure,choice,alpha,others

if not __debug__:
    raise RuntimeError("Run without -O")

W = dict(enumerate((54,170,350,459,500,505,502,474,441,396,330,277,230,157,81),3))
rate = F(67,1000)
credit = {d:F(W[d],10000) for d in W}
L = {d:F(mixed(d-1,0)-mixed(d-1,1),S*N**d)-credit[d]/r for d in W}
T = {d:pressure(d,0)+credit[d]/r for d in W}
assert min(L[d] for d in range(3,14)) >= F(69,1000)
assert min(L.values()) >= F(55,1000) and T[3]<min(L[d] for d in range(3,14))
assert pressure(18,0)<F(564,1000) and pressure(19,0)<F(605,1000)
assert 9*(p-r*F(304,1000))/(1-p+r*F(304,1000)) > p/r


@cache
def joint(d,l,a,c, high=F(304,1000), cutoff=13):
    """Joint distribution of successes among l inputs and all d neighbours.

    A monomial X^j Y^k tracks both counts. A pair uses two of the d
    positions. The Bernoulli label contributes to j in a of those pairs.
    """
    cap = high if d==3 else p/r
    den = N*cap.denominator
    s = int(den*(p+p*cap))
    t = int(den*(p-r*cap))
    assert s==den*(p+p*cap) and t==den*(p-r*cap)
    pair = lambda shared: [(0,0,R*(den-s)),(0,1,R*s),
                           (shared,1,P*(den-t)),(shared,2,P*t)]
    free = lambda used: [(0,0,R),(used,1,P)]
    factors = [pair(1)]*a + [pair(0)]*c
    factors += [free(1)]*(l-a) + [free(0)]*(d-l-a-2*c)
    dist = {(0,0):1}
    for factor in factors:
        nxt = defaultdict(int)
        for (j,k),v in dist.items():
            for x,y,w in factor:
                nxt[j+x,k+y] += v*w
        dist = nxt
    total = N**(d-a-c)*den**(a+c)
    assert sum(dist.values())==total
    z = choice(3,l)
    if l and d > cutoff:
        tau = sum((x-y)*weight for x,y,weight in zip(z,z[1:],polynomial(l-1)))/N**(l-1)
        if tau > high:
            z = [p + high*(x-p)/tau for x in z]
    fee = sum(v*(b[0][k]+z[j]*(b[1][k]-b[0][k])) for (j,k),v in dist.items())
    return F(mixed(d,0),S*N**(d+1))-fee/(total*S)


def active():
    prices = {}
    count = 0
    for d,w in credit.items():
        fee = 0
        for h in range(d+1):
            if h*min(L.values())>T[d]:
                continue
            offset = rate*(h*L[d]-min(T[d],h*max(L.values())))
            for l in range(d-h+1):
                for a in range(min(h,l)+1):
                    for c in range(min(d-h-l,h-a)+1):
                        deficit = w-offset-joint(d,l,a,c)
                        count += 1
                        if d-h>l:
                            fee = max(fee,deficit/(d-h-l))
                        else:
                            assert deficit<=0
        prices[d] = F(-(-fee*10**6//1),10**6)
    assert count==7583 and max(prices.values()) <= F(12,1000)
    print("bivariate products",count,"prices",[int(x*10**6) for x in prices.values()])
    return prices


def covariances():
    count = 0
    for i in (0,1):
        D = [x-y for x,y in zip(b[i],b[i][1:])]
        assert all(x>=y>=0 for x,y in zip(D[1:],D[2:]))
        for l in range(1,18):
            z = choice(3,l)  # the cap p/r never binds
            for seen in (0,1):
                for t in range(1,l+1-seen):
                    w = polynomial(t)
                    rest = polynomial(l-t-seen)
                    a = [sum(x*z[j+seen*i+k] for k,x in enumerate(rest)) for j in range(t+1)]
                    assert all(x>=y for x,y in zip(a,a[1:]))
                    # Cov(A,B) = E[(A-A')(B-B')]/2 on two independent copies.
                    def cov(q):
                        return sum(w[j]*w[k]*(a[j]-a[k])*(D[j+q]-D[k+q])
                                   for j in range(t) for k in range(j+1,t+1))
                    assert cov(0)*R + max(0,9-t)*P*cov(1)>=0
                    count += 1
    print("block comparisons",count)
    assert count==578


if __name__ == "__main__":
    fees = active()
    covariances()
    extra,_ = others()
    cost = lambda d: p*alpha + F(mixed(d,0), S*N**(d+1)) - credit.get(d,0)
    adjusted = {d:cost(d)+extra[d] for d in range(3,80)}
    assert all(adjusted[d]>=adjusted[d+1] for d in range(3,79))
    assert cost(79)+F(8,100000) < adjusted[54]
    total = sum(adjusted[d] for d in range(3,55))
    assert total<F(149787,10000) and max(fees.values())<=F(11905,10**6)
    print("degree-specific bound",float(total),"rate",max(fees.values()))
    print("required ratio",float((15-total)/(2*max(fees.values()))))
