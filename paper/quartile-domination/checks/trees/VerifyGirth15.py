"""Exact checks for the short-cycle bound on WoW II 389a, quartile 15."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from Verify16 import K, SCALE, rows

if not __debug__:
    raise RuntimeError("Run without -O")

p = F(57, 200)
r = 1-p
W = {d: F(a, 10000) for d, a in enumerate(
     (179, 309, 425, 482, 495, 507, 487, 453, 438,
      392, 343, 288, 239, 157, 81), 3)}
D = max(W)
CAP = {d: p/r if d <= 13 else F(304, 1000) for d in W}
PENALTY = {d: F(a, 10000) for d, a in enumerate(
    (69, 99, 125, 131, 121, 126, 117, 92, 98,
     79, 70, 56, 45, 30, 22), 3)}
RATE = F(3, 50)
ERROR = F(8, 100000)


@lru_cache(None)
def binom(n):
    return tuple(comb(n, j) * p**j * r**(n-j) for j in range(n+1))


@lru_cache(None)
def proposal(d, n):
    """Fill the first p units of the binomial distribution; cap influence."""
    z = []
    left = p
    for mass in binom(n):
        z.append(min(left/mass, 1))
        left -= z[-1]*mass
    assert left == 0
    gap = (sum(x*(a-b) for x, a, b in zip(binom(n-1), z, z[1:])) if n else 0)
    assert gap >= 0
    if gap > CAP[d]:
        z = [p+(u-p)*CAP[d]/gap for u in z]
    assert 1 >= z[0] >= z[-1] >= 0
    assert all(a >= b for a,b in zip(z, z[1:]))
    assert sum(x*a for x,a in zip(binom(n), z)) == p
    if n:
        cond = [sum(x*a for x,a in zip(binom(n-1), z[i:])) for i in (0,1)]
        assert 0 <= cond[0]-cond[1] <= CAP[d]
        assert r*cond[0]+p*cond[1] == p
    return z


def active(alpha, cost):
    diff = [a-b for a,b in zip(*cost)]
    mix = [r*a+p*b for a,b in zip(*cost)]
    C = {d: p*alpha+sum(t*mix[min(j,K)] for j,t in enumerate(binom(d)))
         for d in range(3,55)}
    L, T = {}, {}
    for d in W:
        a = sum(t*diff[j] for j,t in enumerate(binom(d)))
        b = sum(t*(mix[j]-mix[j+1]) for j,t in enumerate(binom(d-1)))
        T[d] = alpha-a+W[d]/r
        L[d] = b-W[d]/r
        assert L[d] >= (F(69,1000) if d <= 13 else F(55,1000))
    patterns = 0
    for d in W:
        for h in range(1+min(d, int(T[d]//min(L.values())))):
            for n in range(d-h+1):
                z = proposal(d, n)
                gain = sum(t*(z[k]-p) * sum(s*diff[k+j]
                           for j,s in enumerate(binom(d-n)))
                           for k,t in enumerate(binom(n)))
                dev = h*L[d]-min(T[d],h*max(L.values()))
                loss = PENALTY[d]*(d-h-n)
                assert gain+RATE*dev+loss >= W[d], (d,h,n)
                patterns += 1
    values = [C[d]-W.get(d,0) for d in range(3,55)]
    assert min(values) > 0
    assert all(x>=y for x,y in zip(values, values[1:]))
    final = sum(values)+52*ERROR
    assert final < F(1494674,100000)
    assert patterns == 985 and sum(W.values()) == F(211,400)
    print("active patterns", patterns)
    print("independent", float(sum(C.values())), "credits", sum(W.values()))
    print("base with errors", float(final))
    return final

def others(I, raw):
    # Evaluate integer numerators of expected shifted cost rows.
    # A common denominator at each (u,v,j) avoids any rounding.
    R, P, N = 143, 57, 200
    assert F(R,N) == r and F(P,N) == p
    alpha = SCALE-I
    assert F(alpha,SCALE) < F(12*55,1000)
    assert K == 23
    first = [(57,143), (0,143)]
    second = [(9291,25000), (1691,25000)]
    for data, gap in ((first, CAP[3]), (second, CAP[17])):
        assert F(*data[0]) == p+p*gap
        assert F(*data[1]) == p-r*gap
    for b in raw:
        assert all(x>=y>=0 for x,y in zip(b,b[1:]))
    assert all(x>=y for x,y in zip(*raw))

    @lru_cache(None)
    def average(i,u,v,j):
        if u:
            prev = average(i,u-1,v,j)
            a,b = first[i]
        elif v:
            prev = average(i,u,v-1,j)
            a,b = second[i]
        elif j:
            prev = average(i,u,v,j-1)
            a,b = P,N
        else:
            return tuple(raw[i])
        return tuple((b-a)*x+a*y for x,y in zip(prev, prev[1:]+prev[-1:]))

    def den(u,v,j):
        return 143**u * 25000**v * N**j

    def mixed(u,v,j,c):
        return R*average(0,u,v,j)[c]+P*average(1,u,v,j)[c]

    assert SCALE % ERROR.denominator == 0
    eps = int(ERROR*SCALE)
    # At degree >= 80 at most 11 adapted neighbours can occur.
    assert mixed(0,0,69,0) <= (mixed(0,0,0,K)+eps*N)*N**69
    cases = 0
    worst = (F(0),None)
    for d in range(3,80):
        for c in range(int(d<=D), min(d+1,K)):
            m = d-c
            gap = average(0,0,0,m)[c]-average(1,0,0,m)[c]
            pressure = alpha*N**m-gap
            bill = mixed(0,0,m,c)
            for u in range(min(m,11)+1):
                for v in range(min(m,11)-u+1):
                    if (69*u+55*v)*SCALE*N**m > 1000*pressure:
                        continue
                    j = m-u-v
                    total = mixed(u,v,j,c)
                    inc = total*N**m-bill*den(u,v,j)
                    scale = N**(m+1)*den(u,v,j)
                    assert inc <= eps*scale, (d,c,u,v)
                    if inc*worst[0].denominator > worst[0].numerator*scale*SCALE:
                        worst = F(inc,scale*SCALE),(d,c,u,v)
                    cases += 1
    assert cases == 89445
    print("other patterns", cases, "largest excess", float(worst[0]), worst[1])


def check():
    I, raw = rows()
    cost = [[F(a,SCALE) for a in row] for row in raw]
    base = active(1-F(I,SCALE),cost)
    others(I,raw)
    assert max(PENALTY.values()) == F(131,10000)
    assert base + 2*max(PENALTY.values())*2 < 15
    print("with twice m short cycles", float(base+4*max(PENALTY.values())))
    print("All arithmetic checks passed.")


if __name__ == "__main__":
    check()
