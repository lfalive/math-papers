"""Rational checks for the local cube-tour manuscript. Python 3.10+.

No network, packages, floating-point arithmetic, cached tables or Lean imports.
The finite sums in this program implement the written proof.
"""
from Layers import layer_sum
from Cube14 import caps as polynomial_caps
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm

if not __debug__:
    raise SystemExit("Run Python without -O so all checks are enabled.")

alpha = F(47, 100)
pi_lo, pi_hi = F(157, 50), F(22, 7)


def up_million(x):
    """Integer number of millionths, rounded up."""
    return -((-x * 10**6) // 1)


def sqrt_bracket(x):
    """Inclusive bounds separated by 10^-8."""
    x = F(x)
    t = 10**8
    u = isqrt(t*t*x.numerator // x.denominator)
    assert F(u, t)**2 <= x <= F(u+1, t)**2
    return F(u, t), F(u+1, t)


def vol(d, pi):
    v = F(1 if d % 2 == 0 else 2)
    for k in range(2 + d % 2, d+1, 2):
        v *= 2*pi / k
    return v


def density(d):
    """Lower bound for the coordinate density constant on S^d."""
    x = 1/pi_hi if d % 2 else F(1, 2)
    for k in range(1 if d % 2 else 2, d, 2):
        x *= F(k+1, k)
    return x


def exp_lo(x, n=9):
    assert x >= 0
    return sum(x**i / factorial(i) for i in range(n+1))


def seed(d, L):
    return 17*((1+2*alpha*L)/(alpha*sqrt_bracket(d)[0]))**d / vol(d, pi_lo)


def analytic():
    """Dimension-independent estimates after checking the starting values."""
    assert F(2, 5) > 0 and all(seed(d, F(2, 5)) < F(11, 1000) for d in (28, 29))
    assert ((1+2*alpha*F(2, 5))/alpha)**2 < 4*pi_lo
    assert F(77, 100)*F(29, 28)**3 < 1
    assert F(1, 2) < F(77, 100)**2
    assert density(28) >= 2
    # (k, logarithm bound, interval width, bound for P(r) r^28), scaled.
    grid = [(2, 406, 406, 110), (3, 288, 288, 54),
            (4, 224, 406, 40), (6, 155, 480, 32)]
    total = F()
    for k, h, w, c in grid:
        h, w, c = F(h, 1000), F(w, 1000), F(c, 10000)
        assert exp_lo(h) > F(k+1, k)
        base_sq = F(15, 28) / (1-h*h/4)**2
        assert base_sq < F(77, 100)**2
        assert 14*F(k+1, k)*base_sq**14 < c
        total += 28*w*c
    assert exp_lo(F(406, 1000)) > F(3, 2)
    assert exp_lo(F(288, 1000)) > F(4, 3)
    assert exp_lo(F(480, 1000))**2 > F(15*25, 4*36)
    assert total < F(26, 100)
    # Weighted spherical projection and long edges.
    assert exp_lo(F(66, 100))**2 > F(56, 15)
    assert F(28*14*15, 2**14)*F(66, 100)/(1+F(15, 128)) < F(22, 100)
    assert 29*F(18, 25)**28+28*F(3, 4)**28+9*F(2, 3)**14 < F(44, 1000)
    assert F(2)*F(18, 25)**2/(2*F(18, 25)**2-1) < 29
    assert F(11+4+260+220+44, 1000) < F(54, 100)
    assert exp_lo(F(3, 2)) > F(1000, 224)
    # The two-edge exchanges and the fallback tour on two clusters.
    k = F(12, 5)
    assert 17*(k*(1-k/28)*(1+4*alpha**2)/(28*alpha**2))**14 < F(160,1000)
    assert (1-k/17)**17 < F(275,1000)**2 and ((14+k)/28)**7 < F(25,1000)
    assert (1-k/27)**27 < F(285,1000)**2 and ((18+k)/36)**9 < F(15,1000)
    assert exp_lo(k/2) > F(1000,302)
    assert ((28+k)/56)**14 < F(1,1000)
    assert 1400 + 2*300 <= 2000 and 540 + 2*400 <= 2000
    assert (14-3*k)**2 / 14 >= 3
    assert exp_lo(F(3,2)) > 4
    assert 2*160+400+1000+250 < 2000
    limit = F(4,5)
    assert exp_lo(limit/2) > F(1000,680)
    assert 34*((1+4*alpha**2)*limit/(alpha**2*14))**7 < F(320,1000)


def scaled(coeffs):
    den = lcm(*(x.denominator for x in coeffs))
    return den, [int(x*den) for x in coeffs]


def poly(coeffs, n):
    value = 0
    for c in reversed(coeffs):
        value = value*n+c
    return value


def grids(d, D):
    """For each grid return (density, allowed average squared error)."""
    rows = []
    for v in range(2, 7):
        for n in range(1, d+1):
            m = d - n
            a, b = 5, 3
            # n axes use v levels, m axes use v+1 levels.
            cells = [[0, 0, 0] for _ in range(a*n+b*m+1)]
            for j in range(n+1):
                for k in range(m+1):
                    w = comb(n, j)*comb(m, k)
                    cell = cells[a*j+b*k]
                    cell[0] += w
                    cell[1] += j*w
                    cell[2] += k*w
            total = left = right = 0
            for count, l, r in cells:
                if not count:
                    continue
                total += count
                left += l
                right += r
                p = F(left, n*total)
                q = F(right, m*total) if m else F(0)
                if max(p, q) > F(1, 4):
                    continue
                B = (n/(v-4*p)**2 + m/(v+1-4*q)**2)/d
                rows.append((F(total, v**n*(v+1)**m), B))
    # A higher density with a lower error gives at least as strong a bound.
    best = F(2)
    for rate, B in sorted(rows, reverse=True):
        if B < best:
            best = B
            offset = B*D*D
            yield rate.denominator, rate.numerator, offset.numerator, offset.denominator


def grid_bound(i, rows):
    x = 2*i*i
    return min((a*x*e)//(b*(x*e-z)) for a, b, z, e in rows if x*e > z)


def finite(d, record=None):
    """A left-endpoint bound on separated representatives, 13 <= d <= 27."""
    D = 8000 if d <= 14 else 4000
    assert 13 <= d <= 27
    a = F(d, 2)
    lo, hi = sqrt_bracket(a)
    # Integrated tent envelope outside and inside the unit cube.
    body_den, body = scaled([comb(d, k)*vol(k, pi_hi)*(hi/D)**k*F(2, k+2)
                             for k in range(d+1)])
    ratio = F(d+2, 2) * D**d / (vol(d, pi_lo)*lo**d*body_den)

    def sphere(radius_squared):
        # Weight lower bound divided by u, with u = 2 i^2 / (D^2 radius_squared).
        f = F(2, D**2*radius_squared)
        base = density(d)/2 * f**(d//2) * sqrt_bracket(f)[0]**(d % 2)
        return scaled([base*F(comb(2*k, k), 4**k)*f**k/((a+k)*(a+k+1))
                       for k in range(8)])

    def signs(rho):
        # m is the average sign agreement on a Hamming ball of radius k.
        U = 0
        rows = []
        for k in range(d//2+1):
            U += comb(d, k)
            m = F(comb(d-1, k), U)
            lam = min(m, max(rho*m, 1/(2*m)))
            h = 1-2*lam*m
            offset = D**2*(lam**2+max(h, rho*h))
            rows.append((U, offset.numerator, offset.denominator))
        return rows

    full_den, full = sphere(F(1))
    shells = [(r, signs(F(r, 100)), sphere(F(r, 100)) if r else None)
              for r in (0, 50, 60, 66, 70, 74, 78, 82, 88)]

    def cubic(i):
        # For T=(i/D), s=1-2T^2, use the polynomial (x-s)(x+b)^2.
        Q = D**2
        S = Q-2*i*i
        assert 0 <= S and 2*i >= D
        for j in range(5, 21):
            # b=j/20. Clear denominators in the first three coefficients.
            if 40*S > j*Q:
                continue
            const = 20*(2*j*Q-20*S)-d*S*j*j
            if const > 0:
                yield (d*(Q-S)*(20+j)**2)//const

    rules = list(grids(d, D))
    table = polynomial_caps() if d == 14 else {}
    packed = {}

    def packing(i):
        caps = []
        if 8*i >= D and 2*i <= D:
            caps.append(grid_bound(i, rules))
        if i*10 <= 3*D:
            caps.append((poly(body, i)*ratio.numerator)//(ratio.denominator*i**d))
        if 2*i*i <= D*D:
            caps.append(full_den//(poly(full, i*i)*i**d))
            if 100*i >= 62*D:
                caps.extend(cubic(i))
            if 5*i >= D:
                for r, rows, inner in shells:
                    if r and 200*i*i > r*D*D:
                        continue
                    icap = inner[0]//(poly(inner[1], i*i)*i**d) if r else 0
                    for U, num, den in rows:
                        z = 2*i*i*den
                        if z > num:
                            caps.append(icap + (2**d*z)//(U*(z-num)))
        if 2*i*i > D*D:
            caps.extend([d+1, 2*i*i//(2*i*i-D*D)])
        if 3*i*i >= 2*D*D:
            caps.append(2)
        if i in table:
            caps.append(table[i])
        assert min(caps) >= 2
        packed[i] = min(caps)
        if record is not None:
            record[i] = min(caps)
        return min(caps)

    band = 500 if d <= 15 else 50
    start, end = D//band, 817*D//1000
    if d == 13:
        end = 4400
    else:
        assert 3*end**2 >= 2*D**2
    partials = []
    for lo_i, hi_i in ((start, D//5), (D//5, D//2), (D//2, end)):
        units = 0
        for i in range(lo_i, hi_i):
            last = 0 if i == start else i**d
            units += (packing(i)-2)*((i+1)**d-last)
        partials.append(F(units, D**d))
    initial = 17*(1/(alpha*sqrt_bracket(d)[0])+F(2,band))**d/vol(d, pi_lo)
    budget = initial + sum(partials)
    def local(k, w, key):
        den, coeffs = sphere(w)
        end = isqrt(2*k*D**2//d)+1
        assert d*end*end >= 2*k*D*D and 2*end*end < D*D
        inner_units = 0
        inner = {}
        for i in range(start, end):
            if 2*i*i <= D*D*w:
                cap = den//(poly(coeffs, i*i)*i**d)
            else:
                cap = min(d+1, 2*i*i//(2*i*i-D*D*w))
            cap = min(cap, (poly(body, i)*ratio.numerator)//(ratio.denominator*i**d))
            if 8*i >= D and 2*i <= D:
                cap = min(cap, grid_bound(i, rules))
            assert cap >= 1
            inner[i] = cap
            last = 0 if i == start else i**d
            inner_units += (cap-1)*((i+1)**d-last)
        prescribed = initial + F(inner_units, D**d) + (2*k/d)**(d//2) * ((1+(2*k/d))/2)**(d%2)
        if record is not None:
            record[key] = inner
        return prescribed

    if d == 13:
        assert budget < F(894078, 10**6)
        combined = budget + layer_sum()
        assert combined < F(1483, 1000)
        short = [local(F(k, 5), F(w, 100), -(j+1))
                 for j, (k, w) in enumerate([(6, 33), (12, 55), (14, 61)])]
        assert all(x < F(h, 1000) for x, h in zip(short, (40, 225, 350)))
        return tuple(up_million(x) for x in (initial, *partials, *short, budget, combined))

    assert budget < F(14,10)
    k = F(12,5)
    prescribed = local(k, 4*k/d*(1-k/d), 0)
    assert prescribed < F(160,1000)
    return tuple(up_million(x) for x in (initial, *partials, prescribed, budget))


def exchanges13():
    d = 13
    # For K=6/5, 12/5, 14/5 verify the enclosing squared radii d*w/4.
    a = F(1,6)
    for k,w,r in ((6,33,11), (12,55,23), (14,61,56)):
        h = F(k,5)
        j = k//5
        z = F(r,100)
        assert (1-z)**2 <= 1-(h-j)
        H = j*(1-a)**2 + (d-j-1)*a**2 + (a+(1-2*a)*z)**2
        assert 4*H <= d*F(w,100)
    K = F(14,5)
    assert 3*K < d
    assert ((d+K)/(2*d))**d <= F(40,1000)**2
    assert (1-K/d)**d <= F(207,1000)**2
    assert 40+207 < 250 and 1483+2*250 < 2000
    assert F(1,2)**d < F(12,1000)**2
    assert 2*350 + 1000+250+12 < 2000
    for threshold, cost in [(12,350), (6,225), (2,40)]:
        assert (1-F(threshold,5*d))**d < (1-2*F(cost,1000))**2
    assert 34**2*((1+4*alpha**2)*F(2,5)/(alpha**2*d))**d < F(80,1000)**2


if __name__ == '__main__':
    analytic()
    exchanges13()
    print("d=13, millionths: seed, small, medium, 0.5 to 0.55, three local paths, "
          "subtotal, total")
    print(*finite(13))
    print("Millionths rounded up: d, seed, small, medium, large, local path, global path")
    for dim in range(14, 28):
        print(dim, *finite(dim))
    print("All rational checks passed.")
