"""Small arithmetic checks for The parallelogram equation on prime pairs.

Run with Python 3.10 or later. No external packages are required.
The analytic theorems in the paper are not tested by this script.
"""
from fractions import Fraction as Q
from math import gcd, isqrt
from pathlib import Path
import re

M = 10_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def test_table():
    """Check the entries actually printed by TeX, including completeness."""
    text = Path(__file__).with_name("Offsets.tex").read_text(encoding="utf-8")
    table = {}
    for line in text.splitlines():
        require(line.endswith("\\\\"), line)
        row = [s.strip() for s in line[:-2].split("&")]
        require(len(row) == 9, line)
        for i in (0, 3, 6):
            a, b, c = row[i:i + 3]
            if a == b == c == "":
                continue
            n = int(a)
            require(n not in table, n)
            require((c == "--") == (n % 2 == 0), n)
            table[n] = (int(b), int(c) if n % 2 else None)
    expected = {}
    for p in range(2, isqrt(M) + 1):
        if prime(p):
            n = p * p
            while n <= M:
                if n > 17:
                    expected[n] = p
                n *= p
    require(set(expected) == set(table), set(expected) ^ set(table))
    lean = Path(__file__).with_name("lean").joinpath("PWitness.lean").read_text(encoding="utf-8")
    tests_lean = re.findall(r"private theorem test([0-9]+) .*? := by\n(.*?)\n\n", lean, re.S)
    formal = {int(n): [(int(a), int(b)) for a,b in re.findall(r"⟨([0-9]+), ([0-9]+),", body)]
              for n,body in tests_lean}
    require(set(formal) == set(table), "Lean table")
    checks = 0
    for n, (d, e) in sorted(table.items()):
        tests = [(n, d), (2 * n, e)] if n % 2 else [(n // 2, d)]
        pairs = [(mid + h, mid - h) for mid, h in tests]
        require(formal[n] == (pairs if n % 2 else pairs * 2), (n, formal[n], pairs))
        for mid, h in tests:
            p, q = mid + h, mid - h
            require(p > q > 2 and p - q < n and prime(p) and prime(q), (n, p, q))
            checks += 1
    print(f"{len(table)} higher prime powers, {checks} pairs of distinct primes matched to Lean.")


def test_initial_values():
    """The three residuals have total degree at most two in a and b."""
    for a in map(Q, range(3)):
        for b in map(Q, range(3)):
            c = 2 * b + 2 * a - 1
            d = 2 * c + 2 * a - b
            e = 2 * d + 2 * b - a * c
            h = 2 * c + 2 * b - a
            i = 2 * d + 2 * a - c
            j = (a * d + h - 2 * b) / 2
            k = 2 * j + 2 * a - i
            w = 2 * j + 2 * c - a * b
            u = a * i + e - 2 * j - 2 * d
            v = w + a * c - 2 * k - 2 * b
            z = a * i + h - 2 * k - 2 * c
            require(u + v - 3 * z / 2 == b - 2 * a - 1, (u, v, z))
            require(z == -4 * a * (a - 4) + (2 - 2 * a) * (b - 2 * a - 1), z)
    for a, b in [(0, 1), (4, 9)]:
        f = [0, 1, a, b] + [None] * 14
        for p, q, result in [(3, 2, 5), (5, 2, 7), (7, 3, 4), (5, 3, 8),
                             (7, 2, 9), (11, 3, 11), (11, 2, 13), (11, 5, 16),
                             (17, 3, 17)]:
            for n in (p + q, p - q):
                if n < len(f) and f[n] is not None:
                    continue
                if n == result:
                    continue
                i = next(t for t in range(2, n) if n % t == 0 and gcd(t, n // t) == 1)
                while len(f) <= n:
                    f.append(None)
                f[n] = f[i] * f[n // i]
            if result == p:
                f[p] = Q(f[p + q] + f[p - q], 2) - f[q]
            else:
                f[result] = 2 * f[p] + 2 * f[q] - f[2 * p - result]
        for n in range(1, 18):
            if f[n] is None:
                i = next(t for t in range(2, n) if n % t == 0 and gcd(t, n // t) == 1)
                f[n] = f[i] * f[n // i]
            require(f[n] == (n * n if a else (1 if n % 2 else 0 if n % 4 else 4)), n)
    print("Two polynomial identities and both branches through 17.")


def test_odd_pairs():
    """Read the elimination table and compare formal coefficients."""
    from collections import defaultdict
    text = Path(__file__).with_name("Odd.tex").read_text(encoding="utf-8")
    block = text.split(r"\midrule")[1].split(r"\bottomrule")[0]
    rows = []
    for s in block.strip().splitlines():
        require(s.endswith("\\\\"), s)
        xs = list(map(int, s[:-2].split("&")))
        require(len(xs) == 12, s)
        rows.extend((xs[:6],xs[6:]))
    require(len({tuple(row[:2]) for row in rows}) == len(rows) == 16, "odd tests")
    mon = {6:(2,3), 10:(2,5), 14:(2,7), 24:(3,8)}
    sums = [defaultdict(int) for _ in range(4)]
    for p,q,*weights in rows:
        require(p > q > 2 and prime(p) and prime(q), (p,q))
        for w,terms in zip(weights,sums):
            for k,c in ((p+q,1),(p-q,1),(p,-2),(q,-2)):
                terms[mon.get(k,(k,))] += c*w
    expected = [
        {(5,):2,(2,3):-1,(2,):1,(3,):-2},
        {(4,):2,(2,5):1,(2,):1,(3,):-4,(5,):-4},
        {(2,7):1,(2,):3,(3,):-8,(4,):4,(5,):-8},
        {(3,8):1,(2,):11,(3,):-20,(4,):10,(5,):-24}
    ]
    for terms,target in zip(sums,expected):
        require({k:v for k,v in terms.items() if v} == target, (terms,target))
    # After substitution the degrees in a,b are at most 3 and 2.
    for a in map(Q,range(4)):
        for b in map(Q,range(3)):
            d = (a*b-a+2*b)/2
            c = (-a*d-a+4*b+4*d)/2
            e = (a*d+c-2*b)/2
            h = 2*d+2*b-a
            A = a*e+3*a-8*b+4*c-8*d
            B = b*h+11*a-20*b+10*c-24*d
            require(8*A == a*(a-4)*(a+2)*(b-1), (a,b))
            require(-2*B == (5*a*a-2*a*b+16*a-8*b)*(b-1), (a,b))
    print("Sixteen odd pairs, four linear combinations and two polynomial identities.")


def test_bounds():
    require(sum(prime(n) for n in range(2, 101)) == 25, "prime count")
    require(Q(25, M) + Q(1, 198) < Q(1, 128), "reciprocal sum")
    # log(10000)<10, exp(8)>2560, and sqrt(2)<3/2.
    require(Q(27, 10) ** 10 > M and Q(27, 10) ** 8 > 2560, "exponentials")
    require(Q(1, 2) + Q(3 * 10, 100) + Q(20, M) < 1, "small range")
    require(Q(10 * 32, 2560) <= Q(1, 8), "tail")
    print("Reciprocal-sum bound and numerical margins.")


def test_examples():
    p = 33_010_433
    require(all(prime(x) for x in (p, 101, 809, 194_179)), "example primes")
    require(p + 3 == 4 * 101 ** 2 * 809 and p - 3 == 2 * 5 * 17 * 194_179, "recovery")
    require(809 == 1 + 4 * 202, "progression")
    path = [33, 200000, 207789, 208288, 208291, 208878, 209299, 0]
    for x, y in zip(path, path[1:]):
        require(prime(x + y) and prime(abs(x - y)), (x, y))
        require(400000 <= 2 * max(x, y) <= 420000, (x, y))
    print("Prime-power recovery and seven-edge path.")


def test_local_types():
    for y in range(6):
        residues = {x for x in range(6) if gcd((x + y) * (x - y), 6) == 1}
        expected = {0: {1, 5}, 1: {0}, 5: {0}, 3: {2, 4}, 2: {3}, 4: {3}}
        require(residues == expected[y], y)
        for x in residues:
            if y == 3:
                require(gcd(2 * x + 3, 6) == 1 and (x + 3) % 6 in {1, 5}, x)
            if y == 0:
                require(gcd(x, 6) == 1, x)
    print("All transition types modulo six.")


if __name__ == "__main__":
    test_initial_values()
    test_odd_pairs()
    test_table()
    test_bounds()
    test_local_types()
    test_examples()
