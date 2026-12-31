"""Finite identities used in Gaps in prime rank among Goldbach summands."""
from fractions import Fraction
from itertools import chain, combinations, product
from math import comb, gcd, isqrt, prod


def subsets(xs):
    return chain.from_iterable(combinations(xs, r) for r in range(len(xs)+1))


def sieve():
    # Three residue patterns, including a collision of two shifts on one prime.
    primes = (5, 7, 11)
    tests = 0
    for shifts in [(0,), (2, 7), (4, 16)]:
        banned = {p: {x % p for x in shifts} for p in primes}
        odds = {p: Fraction(len(banned[p]), p-len(banned[p])) for p in primes}

        def f(P, n):
            return prod(-1 if n % p in banned[p] else odds[p] for p in P)

        def weight(P):
            return prod(odds[p] for p in P)

        all_sets = list(subsets(primes))
        for S, T in product(all_sets, repeat=2):
            period = prod(set(S) | set(T))
            total = sum(f(S, n)*f(T, n) for n in range(period))
            assert total == (weight(S)*period if S == T else 0)
            tests += 1
        for top in [1, 7, 13, 36, 55, 385]:
            active = [S for S in all_sets if prod(S) <= top]
            G = sum(map(weight, active))
            for a in (0, 5, 47):
                for length in (1, 8, 43, 397):
                    rows = range(a, a+length)
                    full = sum(sum(f(S, n) for S in active)**2 for n in rows)
                    free = sum(all(n % p not in banned[p] for p in primes) for n in rows)
                    assert free*G**2 <= full <= length*G+top**4
                    tests += 1
    return tests


def classes():
    tests = 0
    for ps in [(2,), (2, 3), (2, 3, 5), (2, 3, 5, 7)]:
        Q = prod(ps)
        phi = prod(p-1 for p in ps)
        for a in range(0, Q, 2):
            valid = sum(gcd(b*(a-b), Q) == 1 for b in range(Q))
            theta = prod(Fraction(p-2, p-1) for p in ps if a % p)
            partial = 2 * prod(1-Fraction(1, (p-1)**2) for p in ps[1:])
            partial *= prod(Fraction(p-1, p-2) for p in ps[1:] if a % p == 0)
            assert phi*theta == valid and theta*Q/phi == partial
            tests += 1
    return tests


def graphs():
    vertices = list(range(5))
    edges = list(combinations(vertices, 2))
    tests = 0
    for E in subsets(edges):
        for S in subsets(vertices):
            live = [e for e in E if set(e) <= set(S)]
            covered = set()
            for x, y in live:
                if x not in covered and y not in covered:
                    covered.update((x, y))
            assert all(covered.intersection(e) for e in live)
            if len(covered) == 4:
                # At least two choices of a single edge and one disjoint pair.
                assert len(live) >= 2
                assert any(len(set(p+q)) == 4 for p, q in combinations(live, 2))
            tests += 1
    return tests


def blocks():
    tests = 0
    for width in range(1, 9):
        for chosen in subsets(list(range(width))):
            S = set(chosen)
            S0 = {x for x in S if x-1 not in S and x+1 not in S}
            for w in range(1, width+1):
                m = [len(S.intersection(range(i, i+w))) for i in range(0, width, w)]
                for b in range(1, width+1):
                    for a in range(b):
                        v = [len(S0.intersection(range(i, i+b)))
                             for i in range(a, width-b+1, b)]
                        assert w*sum(x*x for x in v) <= (2*w+b)*sum(x*x for x in m)
                        tests += 1
            for r in (1, 2, 3):
                for T in (r, r+1, r+4):
                    for t in (1, 3):
                        x, m = len(S0), len(S)
                        assert (x-t-(x >= t)*T)*comb(T, r-1) <= r*comb(m, r)
                        tests += 1
    return tests


def examples():
    prime = [x for x in range(3, 1025, 2)
             if all(x % d for d in range(2, isqrt(x)+1))]
    tests = 0
    for n in range(4, 1025, 2):
        P = [x for x in prime if x < n]
        C = {x for x in P if n-x in P}
        if n == 30:
            assert C == {7, 11, 13, 17, 19, 23}
        rank = {x: i for i, x in enumerate(P)}
        marks = {rank[x] for x in C}
        runs = sum(i-1 not in marks for i in marks)
        for d in (1, 2, 5, 9):
            Z = set()
            for i in sorted(marks):
                for j in range(i+1, i+d+1):
                    if i not in Z and j in marks-Z:
                        Z.update((i, j))
            assert len(C)-runs <= 2*len(Z)
            bad = {x for x in C if {rank[x]+h for h in (-1, 0, 1)} & Z}
            U = C-bad-{n-x for x in bad}
            assert U == {n-x for x in U} and len(C-U) <= 6*len(Z)
            assert all(rank[x]+h not in marks for x in U for h in (-1, 1))
            assert all(abs(rank[x]-rank[y]) > d for x, y in combinations(U, 2))
            span = sum(y-x for x, y in combinations(P, 2) if rank[y]-rank[x] <= d)
            assert span <= n*d*(d+1)//2
            tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run with assertions enabled.")
    counts = {f.__name__: f() for f in (sieve, classes, graphs, blocks, examples)}
    print(counts)
    print("Finite checks", sum(counts.values()))
