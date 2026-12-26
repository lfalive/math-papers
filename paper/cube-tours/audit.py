"""Recompute each packing bound by direct fractions and cell enumeration.

The independent calculations of N_i avoid verify.py's scaled polynomials,
grid-mask enumeration and its sign-agreement formula.
The final comparison reads verify.py's row values and cost column.
"""
from fractions import Fraction as F
from functools import cache
from math import comb, isqrt

import verify


@cache
def ball_volume(k, upper):
    if k < 2:
        return F(k+1)
    pi = F(22, 7) if upper else F(157, 50)
    return 2*pi*ball_volume(k-2, upper)/k


@cache
def coordinate_density(k):
    if k == 1:
        return F(7, 22)
    if k == 2:
        return F(1, 2)
    return F(k-1, k-2)*coordinate_density(k-2)


@cache
def root(q, up=False):
    return F(isqrt(int(10**16*q))+int(up), 10**8)


@cache
def sign_rules(d, rho):
    count, total = 0, F()
    rows = []
    for k in range(d//2+1):
        count += comb(d, k)
        total += comb(d, k)*F(d-2*k, d)
        mean = total/count
        lam = min(mean, max(1/(2*mean), rho*mean))
        offset = max(lam**2+radius*(1-2*lam*mean) for radius in (rho, F(1)))
        rows.append((F(count, 2**d), offset))
    return rows


@cache
def grid_rules(d):
    """Build admissible masks one coordinate at a time."""
    weights = {}
    for n in range(1, d+1):
        m = d-n
        # At each exact weight record count and total ones in each block.
        table = {0: (1, 0, 0)}
        for index in range(d):
            first = index < n
            new = dict(table)
            for cost, (count, left, right) in table.items():
                j = cost+(5 if first else 3)
                a, b, c = new.get(j, (0, 0, 0))
                new[j] = (a+count, b+left+count*first, c+right+count*(not first))
            table = new
        total = l = r = 0
        for cost in sorted(table):
            a, b, c = table[cost]
            total += a
            l += b
            r += c
            if 4*l > total*n or 4*r > total*m:
                continue
            for v in range(2, 7):
                h = F(n*total, v*n*total-4*l)
                j = F(m*total, (v+1)*m*total-4*r) if m else F()
                radius = (n*h*h + m*j*j)/d
                rate = F(total, v**n*(v+1)**m)
                weights[radius] = max(rate, weights.get(radius, 0))
    best = F()
    lines = []
    for radius, rate in sorted(weights.items()):
        if rate > best:
            lines.append((rate, rate*radius))
            best = rate
    return lines


@cache
def grid_cap(d, t):
    u = 2*t*t
    mass = max(a-b/u for a, b in grid_rules(d))
    assert mass > 0
    return 1//mass


@cache
def certificates(d):
    """Independent test via Bernstein weights and rational square-root intervals."""
    from pathlib import Path
    f = Path(__file__).with_name("polynomials.txt" if d==14 else "layers.txt")
    data = {}
    # Coefficients at the vertices from (1-z)^m (1+z)^(d-m).
    basis = []
    for m in range(d+1):
        row = [1]
        for k in range(d):
            sign = -1 if k < m else 1
            row = [x+sign*y for x,y in zip(row+[0], [0]+row)]
        basis.append(row)
    scale = 1 << 120
    tests = 0
    for line in f.read_text(encoding="ascii").splitlines():
        i,*c = map(int,line.split())
        assert len(c)==d+1 and c[0]>0 and min(c)>=0 and 0<i<8000 and i not in data
        values = [sum(a*b for a,b in zip(c,row)) for row in basis]
        data[i] = values[0]//c[0] if d==14 else c
        target = F(d*i*i, 8000**2)
        for m in range(d+1):
            if m >= target:
                assert values[m] <= 0
                tests += 1
            for k in range(1,d+1-m):
                if not m < target < m+k:
                    continue
                p = isqrt(int(scale**2*(target-m)/k))
                upper = 0
                for j in range(k+1):
                    v = comb(k,j)*values[m+j]
                    if v >= 0:
                        upper += v*(p+1)**j*(scale-p)**(k-j)
                    else:
                        upper += v*p**j*(scale-p-1)**(k-j)
                assert upper <= 0, (i,m,k)
                tests += 1
    assert (len(data),tests) == ((587,35895) if d==14 else (134,7272))
    return data


def direct_count(d, i, prefix=False):
    """The minimum integer packing bound at t=i/D."""
    D = 8000 if d <= 14 else 4000
    t = F(i, D)
    a = F(d, 2)
    caps = []
    if prefix or t <= F(3, 10):
        v = sum(comb(d, k)*ball_volume(k, True)*(root(a, True)*t)**k/(k+2)
                for k in range(d+1))
        caps.append((d+2)*v//(ball_volume(d, False)*(root(a)*t)**d))
    if F(1, 8) <= t <= F(1, 2):
        caps.append(grid_cap(d, t))
    if 2*t*t <= 1:
        def sphere(rho):
            u = 2*t*t/rho
            weight = sum(F(comb(2*j, j), 4**j)*u**(d//2+j)/((a+j)*(a+j+1))
                         for j in range(8))
            if d % 2:
                weight *= i*root(2/(rho*D**2))
            return 2//(coordinate_density(d)*weight)

        if prefix:
            rho = prefix if d == 13 else F(48*(5*d-12), 25*d*d)
            if 2*t*t <= rho:
                caps.append(sphere(rho))
            else:
                caps.extend([d+1, (2*t*t)//(2*t*t-rho)])
            return min(caps)
        caps.append(sphere(F(1)))
        if t >= F(1, 5):
            for percent in (0, 50, 60, 66, 70, 74, 78, 82, 88):
                rho = F(percent, 100)
                if rho and 2*t*t > rho:
                    continue
                mass = max(p*(1-b/(2*t*t)) for p, b in sign_rules(d, rho))
                if mass > 0:
                    caps.append(1//mass+(sphere(rho) if rho else 0))
        if t >= F(31, 50):
            sigma = 1-2*t*t
            for j in range(5, 21):
                b = F(j, 20)
                constant = (2*b-sigma)/d-sigma*b*b
                if min(b*b-2*b*sigma, 2*b-sigma) >= 0 and constant > 0:
                    caps.append(((1-sigma)*(1+b)**2)//constant)
    else:
        caps.extend([d+1, 2*t*t//(2*t*t-1)])
    if 3*t*t >= 2:
        caps.append(2)
    if d == 14:
        caps.extend(v for h,v in certificates(14).items() if h<=i)
    return min(caps)


def layers13():
    """Recompute all maxima in reversed order by summation and enumeration."""
    rows = certificates(13)
    assert sorted(rows) == list(range(4400,6529,16))
    last = [0]*14
    total = F()
    largest = 0
    for i in sorted(rows):
        row = rows[i]
        assert row[0] > last[0]
        assert all(a >= b for a, b in zip(row,last))
        first = 6536 if i==6528 else i+16
        step = F(first,8000)**13 - F(i,8000)**13
        offset = F(row[0]-last[0],10**20)
        score = sum(F((a-b)*comb(13,j),10**20)
                    for j,(a,b) in enumerate(zip(row,last)) if j)
        def cost(n):
            return score*n - offset*n*(n-1) + max(n-2,0)*step
        # Starting at n=2, successive differences strictly decrease.
        n = 2
        best = cost(1)
        while True:
            value = cost(n)
            best = max(best,value)
            if cost(n+1)<value:
                break
            n += 1
        largest=max(largest,n)
        total+=best
        last=row
    assert total==verify.layer_sum()
    print("134 simultaneous certificates, 7,272 radical tests, highest peak index",
          largest, flush=True)
    return total


def compare(d):
    D = 8000 if d <= 14 else 4000
    band = 500 if d <= 15 else 50
    start = D//band
    end = 4400 if d == 13 else 817*D//1000
    rows = {}
    result = verify.finite(d, rows)
    prescribed, total = result[-2:]
    numerator = 0
    for i in range(start, end):
        actual = direct_count(d, i)
        assert actual == rows[i], (d, i, actual, rows[i])
        numerator += (actual-2)*((i+1)**d-(i**d if i > start else 0))
    alpha = F(47, 100)
    seed = 17*((1+2*alpha*root(F(d))/band)/(alpha*root(F(d))))**d/ball_volume(d, False)
    cost = F(numerator, D**d)+seed
    if d==13:
        assert result[-2] == -((-cost*10**6)//1)
        cost += layers13()
    assert total == -((-cost*10**6)//1)
    cases = [(0,True,12,prescribed)] if d!=13 else [
        (-(j+1),F(w,100),k,result[4+j])
        for j,(k,w) in enumerate([(6,33), (12,55), (14,61)])]
    local_rows=0
    for key, width, k, expected in cases:
        extra = 0
        i = start
        while i*i*d <= F(2*k,5)*D*D:
            actual = direct_count(d, i, prefix=width)
            assert actual == rows[key][i], (d, i, actual, rows[key][i])
            extra += (actual-1)*((i+1)**d-(i**d if i > start else 0))
            i += 1
        edge = F(2*k,5*d)**(d//2)
        if d % 2:
            edge *= (1+F(2*k,5*d))/2
        cost = F(extra, D**d) + seed + edge
        assert expected == -((-cost*10**6)//1)
        local_rows += i-start
    print(f"d={d}, {local_rows} local and {end-start} global counts. Costs in millionths: "
          f"{[c[-1] for c in cases]}, {total}", flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run Python without -O so all checks are enabled.")
    for dim in range(13, 28):
        compare(dim)
