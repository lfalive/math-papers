"""Integer verification for the tree-component bound on WoW II 389a."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O")
HERE = Path(__file__).resolve().parent
SCALE = 10**10
LOG = 10**14
K = 23


def small_log(num, den):
    # Lower and upper bounds for LOG * log(num/den), 1 <= num/den <= 2.
    assert den <= num <= den * 2 and den > 0
    a, b = num - den, num + den
    if not a:
        return 0, 0
    if 10**7 * a <= b:
        # 2x <= log((1+x)/(1-x)) <= 2x/(1-x^2).
        return 2 * LOG * a // b, (2 * LOG * a * b) // (b*b - a*a) + 1
    # x = a/b <= 1/3. For p_j approximating LOG*x^(2j+1) from below
    # the rounding deficit is at most 1 + (1/9) + ... = 9/8.
    # Thus each summed term loses at most four units.
    p = LOG * a // b
    total = 0
    terms = 16
    for j in range(terms):
        total += (2 * p) // (2*j + 1)
        p = p * (a*a) // (b*b)
    # Tail <= 3 LOG (1/3)^(2 terms+1) / (2 terms+1).
    assert 3 * LOG <= (2*terms + 1) * 3**(2*terms + 1)
    return total, total + 4 * terms + 1


LOG2 = small_log(2, 1)


def log_bounds(num, den):
    assert num > 0 and den > 0
    if num < den:
        a, b = log_bounds(den, num)
        return -b, -a
    shift = num.bit_length() - den.bit_length()
    if num < den << shift:
        shift -= 1
    a, b = small_log(num, den << shift)
    return a + shift * LOG2[0], b + shift * LOG2[1]


def rows(weights="Weights16.txt"):
    data = (HERE / weights).read_text(encoding="ascii")
    Q = [tuple(map(int, line.split())) for line in data.splitlines()]
    assert len(Q) == 159 and all(a >= b >= c >= 0 for a, b, c in Q)
    N = len(Q) + 1
    hlog = [(0, 0)] + [log_bounds(j, N) for j in range(1, N)]
    # Lower bound for SCALE * integral q_h (1 + log(f_h/q_h)).
    intercepts = []
    for h in (1, 2, 3):
        total = 0
        for j, row in enumerate(Q):
            u = row[h-1]
            if u:
                area = (j+1) * hlog[j+1][0] - j * hlog[j][1] - LOG
                total += u * (LOG + log_bounds((h+1) * SCALE, u)[0] + h * area)
        intercepts.append(total // (N * LOG))
    I, I2, I3 = intercepts
    D = max(I - I2, (I - I3 + 1) // 2, (I + 2) // 3)
    expected = {"Weights16.txt": (3677426857, 2308441804, 939439472, 1368993693),
                "Weights4.txt": (2414420680, 1034738392, 0, 1379682288)}
    assert (I, I2, I3, D) == expected[weights]
    assert 0 < D < I < SCALE
    assert 3*D >= I and I-D <= I2 and I-2*D <= I3
    print("scale", SCALE, "intercepts", *intercepts, "I", I, "D", D)

    @lru_cache(None)
    def costs(s, l):
        # Upper bounds for -LOG log g at x = j/N.
        assert s >= 0 and l >= 0 and (s or l >= 2)
        out = []
        for j in range(N):
            if l < 2:
                den, miss = N**s, j**s
            else:
                den = N**(s + 2*l)
                miss = j**(s + 2*l - 2) * (l*N*N - (l-1)*j*j)
            out.append(log_bounds(den, den - miss)[1])
        return out

    @lru_cache(None)
    def charge(h, s, l):
        # Trapezoidal upper sum. Common denominator 2*N*LOG omitted.
        c = costs(s, l)
        return sum(w[h-1] * (c[j]+c[j+1]) for j, w in enumerate(Q))

    def price(u, blocks):
        # u is the number of weak groups; a block of index h is strong.
        if u == 1:
            u = 0
        if u == 0 and len(blocks) == 1:
            return max(0, I - (blocks[0]-1)*D)
        s = sum(1+h for h in blocks)
        v = u * charge(1, s, u-1) if u else 0
        v += sum(charge(h, s-h-1, u) for h in blocks)
        return (v + 2*N*LOG - 1) // (2*N*LOG)

    B = [[SCALE, SCALE, I+D], [I, I]]
    count = 0
    for inside in (0, 1):
        for k in range(3-inside, K+1):
            bound = 0
            for own in range(min(k, 2)+1 if inside else 1):
                for triples in range((k-own)//3 + 1):
                    for pairs in range((k-own-3*triples)//2 + 1):
                        u = k - own - 2*pairs - 3*triples
                        st = [2]*pairs + [3]*triples
                        if inside:
                            st.append(1+own)
                        if own:
                            st.extend([1]*u)
                            u = 0
                        count += 1
                        bound = max(bound, price(u, st))
            B[inside].append(bound)
        for k in reversed(range(K)):
            B[inside][k] = max(B[inside][k], B[inside][k+1])
    assert B[0][:3] == [SCALE, SCALE, I+D] and B[1][:2] == [I,I]
    assert count == 1885
    print("row profiles", count)
    print("outside", *B[0])
    print("inside ", *B[1])
    return I, B

def independent(I, B):
    # q, sampling probability in thousandths, hundredths of claimed threshold
    data = [(9,420,2251), (10,395,2635), (11,370,3044), (12,350,3481),
            (13,330,3944), (14,315,4433), (15,300,4950), (16,285,5493),
            (17,270,6000)]
    for q, z, target in data:
        p = Fraction(z, 1000)
        r = 1-p

        def cost(d):
            value = p * (SCALE-I)
            for k in range(d+1):
                a, b = (row[min(k, K)] for row in B)
                value += comb(d,k) * p**k * r**(d-k) * (r*a + p*b)
            return value/SCALE

        J = 3 + target//100
        slope = cost(J)
        offset = sum(cost(j) - slope for j in range(3, J))
        assert slope > 0 and offset + (target*slope)/100 < q
        print(f"q={q}  p={p}  J={J}  A={float(slope):.9f}"
              f"  B={float(offset):.9f}  threshold>{target}/100")
        if q == 16:
            # For m >= 2 and a >= 1 the global order bound suffices.
            assert slope * 56 + offset - 16 < (1-3*slope)/2
            assert 1 + 3*slope < 2
        if q == 17:
            print("q=17 coefficients", float(offset+60*slope), float(1+3*slope))
            assert offset+60*slope < Fraction(16893, 1000)
            assert 1+3*slope < Fraction(1513, 1000)


def fixed_one(I, B, n, m):
    size = (28*n + 50)//100
    assert n <= 56*m and n >= 59
    den = comb(n,size)
    total = (SCALE-I) * size * den
    for d in range(3, 59):
        cap = min(m, max(0, n-(d-3)*m))
        for i in (0,1):
            for k in range(min(size-i,d)+1):
                total += (cap * B[i][min(k,K)] * comb(d,k)
                          * comb(n-d-1, size-i-k))
    return Fraction(total, den*SCALE)


def fixed(I, B):
    for m in range(2, 11):
        start = 5493*m//100 + 1
        stop = 55*m + 2
        tests = [(fixed_one(I, B, n, m), n) for n in range(start, stop+1)]
        largest, n = max(tests)
        assert largest < 16*m
        if m in (2, 3):
            assert largest < Fraction(31904 if m == 2 else 47922, 1000)
        print(f"m={m}  {start}..{stop}  max={float(largest):.9f} at n={n}")

@lru_cache(None)
def polynomial(n, h, d, own):
    # Number of ways to take h among n points, getting j neighbours of
    # the row among its d neighbours, with prescribed own status if needed.
    free = n - d - int(own >= 0)
    assert free >= 0
    q = h - int(own == 1)
    return tuple(comb(d,j)*comb(free,q-j) if j <= q else 0 for j in range(d+1))


@lru_cache(None)
def multiply(a, b):
    c = [0]*(len(a)+len(b)-1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            c[j+k] += x*y
    return tuple(c)


def check_class(I, B, data):
    n, m, r = data["n"], data["m"], data["r"]
    assert (n,m,r) == (168,3,4)
    e, l = data["e"], data["l"]
    assert e in (0,1) and 0 <= l <= r-e
    sizes = n - 2 - 2*(r-e-l) - l, r-e-l, r-e-l, l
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
        L = e*y + hh[1] + hh[3]
        R = e*x + hh[2] + hh[3]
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
    assert len(prices) == 56 and min(prices) >= 0 and prices[-1] == 0
    E = [[0]*4 for _ in range(4)]
    idx = ((1,0),(2,0),(3,0),(1,2),(1,3),(2,3))
    assert len(data["edges"]) == len(idx)
    for (i,j),v in zip(idx,data["edges"]):
        E[i][j], E[j][i] = v, -v
    assert all(z[0] >= 0 for z in E)
    bill = (fixed_cost + total_weight - 1)//total_weight
    bill += sum(v*(m - 2*int(d==r)) for d,v in enumerate(prices,3))
    checked = 0
    for i, s in enumerate(sizes):
        if not s:
            continue
        group_price = None
        spaces = [range(sizes[j] + 1 - int(i==j)) for j in (1,2,3)]
        for t in product(*spaces):
            degree0 = sum(t) + i.bit_count()
            for d in range(max(3,degree0),59):
                counts = (d-degree0, *t)
                checked += 1
                need = row(i, counts) - prices[d-3] - sum(c*v for c,v in zip(counts,E[i]))
                if group_price is None or need > group_price:
                    group_price = need
        assert group_price is not None
        bill += s * group_price
    print("q=16  n=168  e", e, "l", l, "types", checked, "integer cost", bill)
    assert bill < 48*SCALE
    return bill


def root_cases(I, B):
    data = json.loads((HERE / "Root16.json").read_text(encoding="ascii"))
    assert {(row["e"],row["l"]) for row in data} == {
        (e,l) for e in range(2) for l in range(5-e)}
    maximum = max(check_class(I, B, case) for case in data)
    print("q=16 m=3 n=168  maximum", maximum, "/", SCALE)
    assert len(data) == 9 and maximum == 479560876296
    assert 1000*maximum < 47957*SCALE


def main():
    I, B = rows()
    independent(I, B)
    fixed(I, B)
    root_cases(I, B)
    print("All arithmetic checks passed.")


if __name__ == "__main__":
    main()
