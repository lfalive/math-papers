"""Exact local checks for the degree-16 bound using dependent sampling."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from Verify16 import K, SCALE, rows

if not __debug__:
    raise RuntimeError("Run without -O")

Q = F(527,1000)
p = Q*Q
r = 1-p
rho = (2*Q-1)/p
W = {d: F(z,10**6) for d,z in enumerate((
    10306,17168,19542,20069,20875,19988,18736,
    17283,15740,14185,12672,11236,9898,8655), 3)}
INTERNAL = {5: F(61,10000), 6: F(2,1000)}
BAN = F(23,10000)


def prod(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)


def binomial(n,x):
    return tuple(comb(n,k)*x**k*(1-x)**(n-k) for k in range(n+1))


@lru_cache(None)
def path(n, cycle=False, ends=0):
    """Probability generating polynomial of the number selected.
    For ends=1 or 2 we condition on a centre linked to that many ends.
    """
    assert ends == 0 or (not cycle and n >= ends)
    c = [0]*(n+1)
    for t in range(1<<n):
        k = t.bit_count()
        e = (t & (t>>1)).bit_count()
        if cycle:
            e += (t & 1)*(t>>(n-1))
        if ends:
            e += t & 1
        if ends == 2:
            e += t>>(n-1)
        c[k] += p**k*rho**e
    out = tuple(sum(c[k]*comb(k,j)*(-1)**(k-j) for k in range(j,n+1))
                for j in range(n+1))
    assert min(out) >= 0 and sum(out) == 1
    return out


@lru_cache(None)
def other(n,t=1):
    """Paths and even cycles not containing the distinguished vertex."""
    if not n:
        return [((F(1),),0)]
    result = []
    for j in range(t,n+1):
        for cycle in (False,True):
            if cycle and (j<4 or j%2):
                continue
            for vec,e in other(n-j,j):
                result.append((prod(path(j,cycle),vec), e+j-1+int(cycle)))
    return result


def neighbourhoods(d):
    # j is the selected subgraph degree of the centre,
    # E the number of selected subgraph edges between its neighbours.
    for t in range(d+1):
        for a in range(t//2+1):
            b = t-a
            L = prod(path(a),path(b))
            G = prod(path(a,False,int(a>0)),path(b,False,int(b>0)))
            j = int(a>0)+int(b>0)
            for Y,e in other(d-t):
                yield j, e+t-j, prod(L,Y), prod(G,Y)
        if t>=3 and t%2:
            for Y,e in other(d-t):
                yield 2,e+t-1,prod(path(t),Y),prod(path(t,False,2),Y)


def check():
    I, raw = rows()
    alpha = 1-F(I,SCALE)
    B = [[F(a,SCALE) for a in row] for row in raw]
    assert Q+p < 1 and 0 <= rho <= 1
    diff = [a-b for a,b in zip(*B)]
    assert diff[0] == alpha and diff[-1] >= 0
    assert all(x>=y for x,y in zip(diff,diff[1:]))
    for row in B:
        assert all(x>=y for x,y in zip(row,row[1:]))
        v = row + [row[-1],row[-1]]
        curv = [x-2*y+z for x,y,z in zip(v,v[1:],v[2:])]
        assert min(curv[1:]) >= 0
        assert r*curv[0] + 6*p*curv[1] >= 0

    def dot(v,b):
        return sum(x*b[min(k,K)] for k,x in enumerate(v))

    mix = [r*x+p*y for x,y in zip(*B)]
    C = {d: p*alpha+dot(binomial(d,p),mix) for d in range(3,59)}
    T, L, A, G = {}, {}, {}, {}
    for d in W:
        # Demand and load in the pressure inequality.
        each = binomial(d-1,p)
        margin = sum(x*(mix[k]-mix[k+1]) for k,x in enumerate(each))
        mean = dot(binomial(d,p),diff)
        T[d] = alpha-mean+W[d]/r
        L[d] = margin-W[d]/r
        A[d] = 2*L[d]/alpha
        assert 0 < A[d] < 1
        for j in range(3):
            attenuation = 0 if d<=4 and j==1 else rho
            hit = prod(binomial(d-j,p),binomial(j,p*attenuation))
            G[d,j] = p*(dot(hit,diff)-mean)
        assert 0 == G[d,0] <= G[d,1] <= G[d,2]

    # Each active vertex sees at most floor(T[d]/min L) active neighbours.
    least = min(L.values())
    assert max(T[3],T[4]) < 2*least
    assert min(L[d] for d in range(3,12)) > max(T[3],T[4])
    for d in W:
        min_degree = 2
        cases = 0
        for x in range(1+int(T[d]//L[3])):
            if x and L[d] > T[3]:
                continue
            for y in range(1+int((T[d]-x*L[3])//L[4])):
                if y and L[d] > T[4]:
                    continue
                # x and y count active neighbours of degrees 3 and 4.
                z = int((T[d]-x*L[3]-y*L[4])//min(L[v] for v in range(5,17)))
                h = max(0,d-3*x-4*y-z)
                k = min(F(2),h*A[d])
                min_degree = min(min_degree,int(k))
                gain = G[d,1]*min(1,k) + (G[d,2]-G[d,1])*max(0,k-1)
                assert gain + (x+y)*BAN >= W[d], (d,x,y,h,float(gain))
                cases += 1
        if d in INTERNAL:
            assert min_degree >= 1
        print(f"d={d:2}  T={float(T[d]):.7f}  L={float(L[d]):.7f}"
              f"  cases={cases}  min matched degree={min_degree}")

    for d in range(5,12):
        checked = 0
        for j,e,u,v in neighbourhoods(d):
            if d in INTERNAL and j == 0:
                continue
            bill = p*alpha + dot(u,B[0])-p*dot(v,diff)
            assert bill <= C[d]-G[d,j]+e*INTERNAL.get(d,0), (d,j,e)
            checked += 1
        assert checked == (25, 43, 93, 151, 236, 365, 552)[d-5]
        print("closed neighbourhood patterns", d, checked)

    fees = 2*BAN
    for d,penalty in INTERNAL.items():
        largest = max(min(2*h,(d-h)*2*T[d]/alpha)
                      for h in range(1+int(T[d]//least)))
        assert largest <= (F(2) if d == 5 else F(2866,1000))
        fees += largest*penalty
        print("internal edges", d, float(largest))
    prices = [C[d]-W.get(d,0) for d in range(3,59)]
    assert min(prices) > 0 and all(a>=b for a,b in zip(prices,prices[1:]))
    total = sum(prices)+fees
    print("independent bound", float(sum(C.values())))
    print("credits", float(sum(W.values())))
    print("fees", float(fees))
    print("coefficient", float(total))
    assert fees < F(22532,10**6)
    assert sum(prices)+F(22532,10**6) < F(15999,1000)
    assert total < F(15998284741,10**9)
    assert sum(W.values()) == F(216353,10**6)
    assert sum(C.values()) < F(16192106,10**6)
    print("All arithmetic checks passed.")


if __name__ == "__main__":
    check()
