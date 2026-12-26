"""Degree charges for the four-cycle estimate with unrestricted triangles."""
from itertools import combinations
from TriangleAudit import joint, covariances
from ShortAudit import S,P,R,N,p,r,F,alpha,mixed,pressure,b,conditional,cache,polynomial

if not __debug__:
    raise RuntimeError("Run without -O")

degrees = range(3,18)
H = F(263,1000)
fee = F(11616,10**6)
credits = (9329,15772,34019,45679,50132,51520,50306,47925,
           44210,39711,33574,28202,22753,17076,10986)
charges = (84051,93853,88611,80626,70282,59538,49506,39907,
           31565,24409,19402,13345,8553,2916,0)
w = {d:F(x,10**6) for d,x in zip(degrees,credits,strict=True)}
u = {d:F(x,10**7) for d,x in zip(degrees,charges,strict=True)}
L = {d:F(mixed(d-1,0)-mixed(d-1,1),S*N**d)-w[d]/r for d in degrees}
T = {d:pressure(d,0)+w[d]/r for d in degrees}


def transfer(d,h):
    if h==0: return F()
    eligible = [j for j in degrees if L[j]+(h-1)*min(L.values())<=T[d] and L[d]<=T[j]]
    if not eligible:
        return None
    # For all s >= 0 the expression below bounds the total charge
    # leaving d from below. Try zero and the crossings of any two lines.
    slopes = {F()}
    for i,j in combinations(eligible,2):
        if L[i]!=L[j]:
            s = (u[i]-u[j])/(L[i]-L[j])
            if s>0:
                slopes.add(s)
    return max(h*(u[d]-max(u[j]-s*L[j] for j in eligible))-s*T[d] for s in slopes)


def active():
    assert min(L.values()) >= F(51,1000)
    assert min(L[j] for j in range(3,13)) >= F(77,1000) > T[3]
    count = 0
    least = F(1)
    for d in degrees:
        for h in range(d+1):
            y = transfer(d,h)
            if y is None: continue
            for l in range(d-h+1):
                for a in range(min(h,l)+1):
                    for c in range(min(d-h-l,h-a)+1):
                        margin = joint(d,l,a,c,H,12)+y+fee*(d-h-l)-w[d]
                        assert margin >= 0, (d,h,l,a,c,float(margin))
                        least = min(least,margin)
                        count += 1
    assert count==7808
    print(count, "active patterns. Least slack", float(least))


@cache
def powers(i,u,v):
    """Coefficients of the biased binomials with denominators 143 and 200000."""
    x = int(200000*(p+p*H if i==0 else p-r*H))
    assert F(x,200000)==(p+p*H if i==0 else p-r*H)
    e = polynomial(u,57 if i==0 else 0,143)
    f = polynomial(v,x,200000)
    return tuple(sum(e[t]*f[k-t] for t in range(max(0,k-v),min(u,k)+1))
                 for k in range(u+v+1))


def value(i,u,v,j,c):
    return sum(z*conditional(i,j,c+a) for a,z in enumerate(powers(i,u,v)))


def others():
    assert alpha < 13*F(51,1000)
    assert pressure(18,0) < F(557,1000)
    assert pressure(19,0) < F(568,1000)
    assert pressure(20,0) < F(578,1000)
    assert 8*(p-r*H)/(1-p+r*H)>p/r
    count = 0
    by_degree = {}
    for d in range(3,81):
        bound = F()
        for c in range(int(d<=17),min(d,22)+1):
            n = d-c
            baseline = mixed(n,c)
            U = pressure(d,c)
            for u in range(min(n,12)+1):
                for v in range(min(n-u,12-u)+1):
                    if 77*u+51*v > 1000*U:
                        continue
                    j = n-u-v
                    bill = R*value(0,u,v,j,c) + P*value(1,u,v,j,c)
                    denom = 143**u * 200000**v
                    extra = F(bill*N**(u+v)-baseline*denom, S*N**(n+1)*denom)
                    bound = max(bound,extra)
                    count += 1
        by_degree[d] = bound
    tail = F(mixed(69,0), S*N**70)-F(mixed(0,23),S*N)
    assert count==88046 and tail<=F(8,100000)
    assert max(by_degree.values())<F(63,10**8)
    print(count, "other patterns. Sum of positive excesses",
          float(sum(by_degree[d] for d in range(3,55))))
    return by_degree


if __name__ == "__main__":
    active()
    covariances()
    extra = others()
    cost = lambda d: p*alpha + F(mixed(d,0), S*N**(d+1)) - w.get(d,0)
    adjusted = {d:cost(d)+extra[d] for d in range(3,81)}
    assert all(adjusted[d]>=adjusted[d+1]>0 for d in range(3,80))
    assert cost(80)+F(8,100000) < adjusted[54]
    total = sum(adjusted[d] for d in range(3,55))
    print("degree-specific bound",float(total),"arc fee",fee)
    assert total < F(14969,1000)
    assert F(14969,1000)+2*F(4,3)*fee<15
    print("Required number of counted squares exceeds 4m/3.")
