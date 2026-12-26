"""Small multiplicities via uniform sampling with zero, one or two roots."""
from Verify16 import SCALE, K, HERE, polynomial, multiply, rows
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
import json


def fixed(I, B, n, m, size):
    total = (SCALE-I)*size
    den = comb(n, size)
    for d in range(3, 3 + (n+m-1)//m):
        cap = min(m, n-(d-3)*m)
        assert cap > 0 and d < n
        for state in (0, 1):
            total += Fraction(cap * sum(z * B[state][min(j,K)] for j,z in
                enumerate(polynomial(n,size,d,state))), den)
    return total/SCALE


def single(I, B, n, m, r, y, plans):
    # y is the number of high neighbours of the root.
    t = n-1-y
    W = sum(p[-1] for p in plans)
    cost = 0
    for x,z,h,w in plans:
        assert x in (0,1) and 0 <= z <= y and 0 <= h <= t and w > 0
        cost += w*((SCALE-I)*(x+z+h) + B[x][r-y+z])
    cost = Fraction(cost,W)
    def row(i,d,b):
        total = 0
        for x,z,h,w in plans:
            for state in (0,1):
                p = polynomial(y,z,b,state if i else -1)
                q = polynomial(t,h,d-i-b,-1 if i else state)
                bill = sum(v*B[state][min(j+i*x,K)] for j,v in enumerate(multiply(p,q)))
                total += Fraction(w*bill, W*comb(y,z)*comb(t,h))
        return total
    @lru_cache(None)
    def value(i,d):
        return max(row(i,d,b) for b in range(min(y-i,d-i)+1))
    D = []
    for d in range(3,57):
        D.extend([d]*(m-int(r==d)))
    D = D[:n-1]
    assert len(D) == n-1 and max(D) <= t-1
    assert 0 <= y <= r and r in (3,4)
    cost += sum(value(0,d) for d in D)
    if y:
        cost += sum(sorted((value(1,d)-value(0,d) for d in D), reverse=True)[:y])
    return cost/SCALE

def check_class(I, B, data):
    n, m, r = data["n"], data["m"], data["r"]
    r1, r2 = r
    a, b = data["g"]
    assert 0 <= a <= r1 and 0 <= b <= r2
    twin = n == 92 and (r1,r2,a,b,data["e"],data["l"]) == (3,4,3,4,0,0)
    e, l = data["e"], data["l"]
    assert e in (0,1) and 0 <= l <= min(a,b)-e
    sizes = n - 2 - a - b + 2*e + l, a-e-l, b-e-l, l
    assert sum(sizes) == n-2 and min(sizes) >= 0
    plans = data["plans"]
    total_weight = sum(t[-1] for t in plans)
    assert total_weight > 0
    fixed_cost = 0
    parameters = []
    for x, y, *hh, w in plans:
        assert len(hh) == 4 and x in (0,1) and y in (0,1) and w > 0
        count = 1
        for s, h in zip(sizes,hh):
            assert 0 <= h <= s
            count *= comb(s,h)
        L = r1-a + e*y + hh[1] + hh[3]
        R = r2-b + e*x + hh[2] + hh[3]
        fixed_cost += w*((SCALE-I)*(sum(hh)+x+y) + B[x][L] + B[y][R])
        parameters.append((x, y, hh, w, count))

    @lru_cache(None)
    def weighted(n0, h0, k0, self0, state, shift):
        poly = polynomial(n0, h0, k0, self0)
        return sum(x * B[state][min(j+shift,K)] for j, x in enumerate(poly))

    def row(i, hits):
        total = 0
        for x, y, hh, w, count in parameters:
            bill = 0
            shift = (i & 1)*x + (i >> 1)*y
            for state in (0,1):
                vals = (1,)
                for j in (1,2,3):
                    factor = polynomial(sizes[j], hh[j], hits[j], state if i==j else -1)
                    vals = multiply(vals, factor)
                for k, coeff in enumerate(vals):
                    if coeff:
                        bill += coeff * weighted(sizes[0], hh[0], hits[0],
                            state if i==0 else -1, state, k+shift)
            total += w * ((bill + count-1)//count)
        return (total + total_weight-1)//total_weight

    prices = data["prices"]
    assert len(prices) == 54 and min(prices) >= 0 and prices[-1] == 0
    bill = (fixed_cost + total_weight - 1)//total_weight
    bill += sum(v*(m - int(d==r1) - int(d==r2)) for d,v in enumerate(prices,3))
    if twin:
        bill += row(2, (0,0,3,0)) - prices[4-3]
    checked = 0
    for i, s in enumerate(sizes):
        if not s:
            continue
        group_price = None
        spaces = [range(sizes[j] + 1 - int(i==j)) for j in (1,2,3)]
        for t in product(*spaces):
            degree0 = sum(t) + i.bit_count()
            for d in range(max(3,degree0),57):
                counts = (d-degree0, *t)
                checked += 1
                need = row(i, counts) - prices[d-3]
                if group_price is None or need > group_price:
                    group_price = need
        assert group_price is not None
        bill += (s - int(twin and i==2)) * group_price
    return bill, checked


def verify(I, B):
    # q, m, a, sample size for all N <= 4(q-2)m+3a.
    samples = [(5,m,1,t) for m,t in enumerate([52,59,65],8)]
    samples += [(q,3,3,t) for q,t in [(6,25),(7,28),(9,33),(10,36)]]
    samples += [(q,m,2,t) for q,sizes in [
        (6,[32,40,48,55]), (7,[45,54,63]), (8,[60,70]),
        (9,[65,76]), (10,[59,70,82]), (11,[50,62,75,87]), (12,[53,66,79,92])]
        for m,t in enumerate(sizes,8-len(sizes))]
    samples += [(13,3,2,42)] + [(13,m,1,14*m-3) for m in range(17,24)]
    for q,m,a,t in samples:
        n = 4*(q-2)*m+3*a
        assert fixed(I,B,n,m,t) < q*m+(m-1)*a
    assert len(samples) == 37
    print("upper endpoints by padded sampling", len(samples))

    # q=13, m>=24, a=1, i.i.d. sample.
    p = Fraction(315,1000)
    r = 1-p
    def cost(d):
        return (p*(SCALE-I) + sum(comb(d,j)*p**j*r**(d-j)*
            (r*B[0][min(j,K)]+p*B[1][min(j,K)]) for j in range(d+1)))/SCALE
    A = cost(47)
    T = sum(cost(d) for d in range(3,47))
    assert T < 14 and 24*(14-T) > 1+3*A
    print('q=13 m>=24', float(T), float(A))

    # q, m, a, N limit for direct exclusion, sample size.
    other = [(5,3,2,41,21), (8,3,3,80,31), (8,5,2,125,50), (9,5,2,145,54),
             (12,2,4,91,27), (12,3,2,125,39), (13,2,3,96,28),
             (13,15,1,662,208), (13,16,1,706,222),
             (14,2,2,101,29), (15,2,0,101,29), (15,3,0,151,44)]
    for q,m,a,n,t in other:
        limit = 4*(q-2)*m+3*a
        assert n == limit-1 or q == 15
        bill = fixed(I,B,n,m,t)
        assert bill < q*m+(m-1)*a
        print("padded",n,m,t,float(bill),"<",q*m+(m-1)*a)

    for n,m,goal,plans in [
        (42,3,19,[[(0,0,21,1)],[(0,1,20,1)],
                [(0,1,19,11),(1,1,18,9)],[(0,2,18,4),(1,0,19,1)]]),
        (81,3,30,[[(0,0,31,1)],[(0,1,30,1)],[(0,1,30,1)],
                [(0,2,29,13),(1,0,31,7)]]),
        (146,5,53,[[(0,0,54,1)],[(0,1,54,1)],[(0,1,53,1)],
                [(0,2,52,31),(1,0,54,19)]]),
        (707,16,223,[[(0,0,220,1)],[(0,1,220,1)],[(0,1,220,1)],
                [(0,2,219,11),(1,0,221,9)]])]:
        assert len(plans) == 4
        maximum = max(single(I,B,n,m,3,y,u) for y,u in enumerate(plans))
        print('one root',n,m, float(maximum), '<', goal)
        assert maximum < goal

    data = json.loads((HERE / "FewRoots.json").read_text(encoding="ascii"))
    total = 0
    for n,m,s,goal in [(92,2,27,28), (97,2,28,29), (102,2,28,30),
                       (126,3,39,40), (126,5,49,48), (663,15,0,209)]:
        if n != 663:
            singles = []
            for r in ([3] if n==102 else [3,4]):
                number = 2 if n==92 and r==3 else 3
                for y in range(number):
                    z = int(y>0)
                    singles.append(single(I,B,n,m,r,y,[(0,z,s,1)]))
            if n == 102:
                singles.append(single(I,B,n,m,3,3,[(0,2,27,19),(1,0,29,21)]))
            print('one root',n,m,len(singles), float(max(singles)), '<', goal)
            assert max(singles) < goal
        if n == 102:
            continue
        required = {(3,4,a,b,e,l) for a in ([2,3] if n==92 else [3])
            for b in ([4] if n==663 else [3,4])
            for e in (0,1) for l in range(a+1-e)}
        if n == 92:
            required.update((4,4,4,4,e,l) for e in (0,1)
                            for l in range(5-e) if (e,l)!=(1,3))
        cases = [p for p in data if p['n']==n and p['m']==m]
        assert len(cases)==len(required)
        assert {(*p["r"],*p["g"],p["e"],p["l"]) for p in cases} == required
        results = [check_class(I,B,p) for p in cases]
        maximum = max(bill for bill,_ in results)
        count = sum(c for _,c in results)
        print('two roots',n,m,len(cases),count,maximum,'/',SCALE,'<',goal)
        assert maximum < goal*SCALE
        total += count
    assert len(data) == 81 and total == 142578
    print('checked joint row types',total)


if __name__ == "__main__":
    verify(*rows())
