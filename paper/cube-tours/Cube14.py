"""Exact upper bounds for continuous cube packings in dimensions 13 and 14."""
from functools import cache
from math import comb
from pathlib import Path

D = 8000
d = 14


def require(condition, context):
    if not condition:
        raise ValueError(context)


def vertex_sum(m, c, d=d):
    return sum(value * sum((-1)**j * comb(m, j) * comb(d-m, k-j)
                           for j in range(k+1))
               for k, value in enumerate(c))


def check(i, c, d=d):
    """Verify a polynomial at threshold i/D in dimension d."""
    require(len(c)==d+1 and c[0] > 0 and min(c) >= 0, ("coefficients", i))
    dist = d*i*i
    values = [vertex_sum(m, c, d) for m in range(d+1)]
    count = 0
    for m in range(d+1):
        if m*D*D >= dist:
            require(values[m] <= 0, ("corner", i, m))
            count += 1
            continue
        diff = values[m:]
        forward = []
        while diff:
            forward.append(diff[0])
            diff = [y-x for x,y in zip(diff, diff[1:])]
        for f in range(1, d-m+1):
            r, s = dist-m*D*D, f*D*D
            if r >= s:
                continue
            # The monomial expansion at sqrt(r/s), multiplied by s^(f//2).
            terms = [comb(f,j)*forward[j]*r**(j//2)*s**(f//2-j//2)
                     for j in range(f+1)]
            A = sum(terms[::2])
            B = sum(terms[1::2])
            if B >= 0:
                ok = A <= 0 and A*A*s >= B*B*r
            else:
                ok = A <= 0 or A*A*s <= B*B*r
            require(ok, ("fractional", i, m, f))
            count += 1
    return values[0]//c[0], count


def read():
    path = Path(__file__).with_name("polynomials.txt")
    for row in path.read_text(encoding="ascii").splitlines():
        i, *c = map(int, row.split())
        yield i, c


@cache
def caps():
    bounds = {}
    total = 0
    for i, c in read():
        cap, count = check(i, c)
        require(0 < i < D and i not in bounds and cap >= 2, i)
        bounds[i] = cap
        total += count
    print("Multiaffine bounds:", len(bounds), "polynomials,", total, "tests.")
    best = None
    result = {}
    for i in range(D+1):
        if i in bounds:
            best = bounds[i] if best is None else min(best, bounds[i])
        if best is not None:
            result[i] = best
    return result


if __name__ == "__main__":
    caps()
