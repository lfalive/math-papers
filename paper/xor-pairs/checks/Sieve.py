"""Exact small cases of the weight identities and the four linear forms.

The tests do not evaluate the asymptotic estimates in the paper.
Python 3.10 and newer, standard library only.
"""
from fractions import Fraction
from itertools import combinations
from math import lcm, prod

PRIMES = 5, 7, 11, 13


def require(h, details):
    if not h:
        raise ValueError(details)


def check_weights():
    """Every nonempty divisor-closed family on four primes, including {1}."""
    n = prod(PRIMES)
    fac = {prod(C): C for j in range(5) for C in combinations(PRIMES, j)}
    ds = sorted(fac)
    sub = {d: [e for e in ds if d % e == 0] for d in ds}
    mu = {d: (-1) ** len(fac[d]) for d in ds}
    count = 0
    for mask in range(1, 1 << len(ds), 2):
        E = {d for i, d in enumerate(ds) if mask >> i & 1}
        if not all(E.issuperset(sub[d]) for d in E):
            continue
        for t in range(1, 5):
            g = {d: Fraction(t ** len(fac[d]), d) for d in ds}
            u = {d: g[d] / prod(1 - g[p] for p in fac[d]) for d in ds}
            prob = {d: u[d] * prod(1 - g[p] for p in PRIMES) for d in ds}
            G = sum(u[d] for d in E)
            w = {d: mu[d] * sum(u[k] for k in E if k % d == 0) / (G * g[d])
                 for d in E}
            require(w[1] == 1 and max(map(abs, w.values())) == 1, (E, t))
            for e in E:
                a = sum(w[d] * g[d] for d in E if d % e == 0)
                require(a == mu[e] * u[e] / G, (E, t, e))
            diagonal = sum(w[d] * w[e] * g[lcm(d, e)] for d in E for e in E)
            direct = sum(prob[d] * sum(w[k] for k in E if d % k == 0) ** 2
                         for d in ds)
            require(diagonal == direct == 1 / G, (E, t))
            require(sum(prob.values()) == 1 and prob[n] == g[n], (E, t))
            count += 1
    require(count == 668, count)
    print(count, "exact comparisons for the Selberg square")


def submasks(r):
    while True:
        yield r
        if r == 0:
            return
        r = (r - 1) & r


def check_forms():
    """Vary each colour class in turn. Test both formulas for every word."""
    count = cases = 0
    for b in range(1, 7):
        N = 1 << b
        for n in (4 * N, 4 * N + 2, 8 * N - 2):
            for r in range(1, N):
                for free in (r, r ^ (N - 1)):
                    for h in submasks(free ^ (N - 1)):
                        a, c = 2, 2 * h + 1
                        ap = -2 if free == r else 2
                        cp = 2 * (h ^ r) + 1
                        forms = ((a, c), (ap, cp), (-a, n - c), (-ap, n - cp))
                        det = prod(A * D - B * C for (A, B), (C, D)
                                   in combinations(forms, 2))
                        require(det != 0, (N, n, r, h, free))
                        for q in PRIMES:
                            if det % q:
                                roots = {x for x in range(q)
                                         if any((A * x + B) % q == 0 for A, B in forms)}
                                require(len(roots) == 4, (forms, q))
                        cases += 1
                        for y in submasks(free):
                            x = h + y
                            p, pp = 2 * x + 1, 2 * (x ^ r) + 1
                            values = tuple(A * y + B for A, B in forms)
                            require(values == (p, pp, n - p, n - pp), (N, r, x))
                            count += 1
    print(cases, "families of four distinct roots and", count, "evaluations")


if __name__ == "__main__":
    check_weights()
    check_forms()
