"""Exact checks for the four residue classes and the three critical cycles."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O to retain the checks.")

STATES = ((1, 0), (0, 1), (1, 1), (1, 2))
SCALE = 10**9
ROUNDED = (592870942, 1355173946, 2684855274)
INTEGERS = [
    [(254760000000,1159600000000),(642944000000,1099657000000),
     (643201594450,1099388879979)],
    [(649044473364,1093350000000)],
    [(257180000000,1137430000000),(722690484642,1004212705543),
     (726208734813,1000000000000)],
    [(428630000000,1308880000000),(547468309293,1200000000000),
     (550640000000,1194140000000)]]

X = ((F(1), F(2)), (F(1), F(3,2)))
Y = ((F(2,3), F(5,6)), (F(1,2), F(3,4)))
Z = ((F(1,6), F(5,12)), (F(7,36), F(29,72)))


def row(f, M):
    return tuple(f[0]*a + f[1]*b for a, b in zip(*M))


def mul(A, B):
    return tuple(row(f, B) for f in A)


T = mul(mul(Y, X), X)
IDENTITIES = {
    # start, finish, divisors, averages, target row (zero-based)
    (3,3,3,3,3,1): Z,  # f_D Z = alpha f_D
    (2,2,1,3,2,2): Y,  # f_C Y = beta f_C
    (2,1,1,3,2,0): Y,  # f_B Y = beta g_C
    (0,2,1,1,1,1): X,  # g_C X = gamma g_A
    (1,0,1,1,1,2): X,  # g_A X = gamma f_B
}


def choices(s, t):
    z = (s + t) % 3
    assert s or t
    if not z:
        return [(3, a) for a in range(3)]
    return [(1, z), (5, 3-z), (7, z)]


def arcs():
    """Enumerate residue transitions. Matrix rows act on (s,t) as a column."""
    for i, (s, t) in enumerate(STATES):
        for u, c in choices(s, t):
            for v, d in choices(t, c):
                h = int(u == 1) + int(v == 1)
                x = (F(1, u), F(1, u))
                y = (F(1, u*v), F(1+u, u*v))
                a, b = c, d
                for k in range(1, 7):
                    a, b = b, 2*(a+b) % 3
                    x, y = y, tuple((w+z)/2 for w, z in zip(x, y))
                    j, = [j for j, (r, q) in enumerate(STATES)
                          if (a, b) in ((r, q), ((-r) % 3, (-q) % 3))]
                    yield i, j, u, v, k, h, x, y


def root(M, coefficients):
    # If rho is the larger root, (M21/(rho-M11), 1) is a left eigenvector.
    a, b, c = coefficients
    (u, v), (w, z) = M
    assert min(u,v,w,z) > 0 and a > 0
    assert u+z == F(-b,a) and u*z-v*w == F(c,a)
    t = 10**14
    d = b*b-4*a*c
    r = isqrt(d*t*t)
    assert r*r < d*t*t < (r+1)*(r+1)
    out = [F(-b*t+r+i, 2*a*t) for i in (0,1)]
    assert out[0] > u and out[1]-z < 2*w  # right eigenvector in the cone
    return out


def table(alpha, beta, tau, gamma):
    # Every coordinate is nonincreasing in each displayed argument.
    def eigen(M, rho, y):
        return y*M[1][0]/(rho-M[0][0]), y

    def pulled(f, M, cost):
        return tuple(x/cost for x in row(f, M))

    B = eigen(T, tau, F(109335, 100000))
    C = eigen(Y, beta, F(1))
    D = eigen(Z, alpha, F(6,5))
    gC = pulled(B, Y, beta)
    gA = pulled(gC, X, gamma)
    return [[(F("0.25476"),F("1.15960")), (F("0.642944"),F("1.099657")), gA],
            [B],
            [(F("0.25718"),F("1.13743")), gC, C],
            [(F("0.42863"),F("1.30888")), D, (F("0.55064"),F("1.19414"))]]


def bounds():
    a = root(Z,(72,-41,-1))
    b = root(Y,(12,-17,1))
    t = root(T,(48,-469,1))
    unit = 10**14
    low, high = t[0]/b[1], t[1]/b[0]
    g = [F(isqrt((unit*unit*x).__floor__())+i,unit) for i,x in enumerate((low,high))]
    assert g[0]**2 <= low <= high <= g[1]**2
    assert 0 < a[1] < 1 < b[0] and b[0]**2 > a[1]*g[1]
    assert all(x<y for x,y in (a,b,t,g))
    rows = [table(a[i],b[i],t[i],g[i]) for i in (1,0)]
    for U, V, W in zip(*rows, INTEGERS):
        assert len(U) == len(V) == len(W)
        for lower, upper, pair in zip(U, V, W):
            for lo, hi, n in zip(lower, upper, pair):
                assert n-F(1,2) < lo*10**12 <= hi*10**12 < n+F(1,2)
    return [a[0], b[0], g[0]], rows[0], rows[1], a, b, g


def vertices(U):
    # Successive intersections and the two endpoints, in increasing order.
    cut = [F(0)]
    for (x, y), (s, t) in zip(U, U[1:]):
        assert x < s and t < y
        cut.append((y-t)/(s-x))
    cut.append(F(2))
    assert all(a < b for a, b in zip(cut, cut[1:]))
    return cut


def check(rounded=False):
    factors, low, high, _, _, _ = bounds()
    if rounded:
        factors = [F(u, SCALE) for u in ROUNDED]
        low = high = [[(F(x,10**12), F(y,10**12)) for x,y in rows]
                      for rows in INTEGERS]
    total = checks = rows = 0
    identities = set()
    worst = F(1)
    for i, j, u, v, k, h, x, y in arcs():
        total += 1
        for ix, (p, q) in enumerate(high[j]):
            rows += 1
            key = (i, j, u, v, k, ix)
            if not rounded and key in IDENTITIES:
                assert (x, y) == IDENTITIES[key]
                identities.add(key)
                continue
            # The difference to each target row is linear between breakpoints.
            for r in vertices(low[i]):
                rhs = factors[h] * max(a*r+b for a,b in low[i])
                lhs = p*(x[0]*r+x[1]) + q*(y[0]*r+y[1])
                assert lhs < rhs, (i, j, u, v, k, ix, r)
                checks += 1
                worst = min(worst, rhs-lhs)
    assert (total, rows, checks) == (216, 560, 1964 if rounded else 1946)
    assert identities == (set() if rounded else set(IDENTITIES))
    assert worst > (F(3,10**10) if rounded else F(5,10**7))
    print("Rational" if rounded else "Algebraic", total, "transitions,", rows,
          "rows,", len(identities), "exact identities,", checks, "strict comparisons.")
    print("Least certified slack exceeds", (worst*10**12).__floor__(), "/ 10^12.")


def log_bounds(x):
    # The series for twice the inverse hyperbolic tangent has a geometric tail.
    assert x > 1
    z = (x-1)/(x+1)
    n = 60
    s = 2*sum(z**(2*m+1)/(2*m+1) for m in range(n))
    return s, s + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def decimals():
    _, _, _, a, b, g = bounds()
    den_lo = 2*log_bounds(b[0]/a[1])[0]
    den_hi = 2*log_bounds(b[1]/a[0])[1]
    theta = (log_bounds(1/a[1])[0]/den_hi, log_bounds(1/a[0])[1]/den_lo)
    eta = (log_bounds(b[0]**2/(a[1]*g[1]))[0]/den_hi,
           log_bounds(b[1]**2/(a[0]*g[0]))[1]/den_lo)
    for name, bounds_, digits in (("theta", theta, 316180751), ("eta", eta, 86494442)):
        assert F(digits, SCALE) < bounds_[0] <= bounds_[1] < F(digits+1, SCALE)
        print(name, "lies strictly between", digits, "and", digits+1, "in billionths.")
    a1, b1, c1 = (F(x,SCALE) for x in ROUNDED)
    r = F(10000330689, 10**10)
    assert a1*r**15809 <= 1 and b1 <= r**9191 and c1 <= r**29867
    assert log_bounds(1/a1)[0]/(2*log_bounds(b1/a1)[1]) > F(31618, 100000)


if __name__ == "__main__":
    check()
    check(rounded=True)
    decimals()
