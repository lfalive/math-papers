"""Small exact checks of the space and the primitive frequency argument."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def basis(P, d):
    s = len(P)
    h = max(1, d // 2)
    vectors = [[int(i * h // s == k) for i in range(s)] for k in range(h)]
    # Periodic indicators for m span all characters of period dividing m.
    # Union over m <= Y therefore gives exactly the Farey part of the space.
    for m in range(1, isqrt(d // 2) + 1):
        vectors.extend([int(p % m == a) for p in P] for a in range(m))
    result = []
    for v in vectors:
        for u, norm in result:
            c = dot(u, v) / norm
            if c:
                v = [b - c * a for a, b in zip(u, v)]
        norm = F(dot(v, v))
        if norm:
            result.append((v, norm))
    assert 1 <= len(result) <= d
    return result


def mu(n):
    sign = 1
    for j in range(2, isqrt(n) + 1):
        if n % j == 0:
            if n % (j * j) == 0:
                return 0
            n //= j
            sign *= -1
    return sign if n == 1 else -sign


def ram(m, x):
    return sum(j * mu(m // j) for j in range(1, m + 1) if gcd(m, x) % j == 0)


def check(P, Q, T, d):
    X = max(max(P), max(Q))
    s = len(P)
    rows = [[int(n - p in Q) for p in P] for n in T]
    M = sum(map(sum, rows))
    b = basis(P, d)
    E = sum(dot(r, u) ** 2 / norm for r in rows for u, norm in b)
    assert M >= E >= F(d * M, 6 * s)
    # H_(2d) >= log(2d).
    harmonic = sum(F(1, i) for i in range(1, 2 * d + 1))
    assert E * 192 * s * X >= M * M * harmonic
    w = {q: sum(p + q in T for p in P) for q in Q}
    assert sum(w.values()) == M
    Y = isqrt(d // 2)
    total = 0
    for m in range(1, Y + 1):
        phi = ram(m, 0)
        linear = sum(a * ram(m, q) for q, a in w.items())
        square = sum(a * b * ram(m, q - r) for q, a in w.items() for r, b in w.items())
        assert abs(linear - mu(m) * M) <= s * m
        assert linear ** 2 <= phi * square
        if mu(m) and M >= 2 * s * m:
            assert 4 * phi * square >= M * M
        total += square
    assert total <= s * (2 * X + Y ** 2) * E
    return E


def main():
    P, Q = [3, 5, 11], {3, 5}
    S = sorted({p + q for p in P for q in Q})
    assert check(P, Q, S, 1) == F(8, 3)
    cases = 0
    for k in range(len(S) + 1):
        for T in combinations(S, k):
            for d in range(1, len(P) + 1):
                check(P, Q, T, d)
                cases += 1
    Q = {q for q in range(2, 80) if all(q % i for i in range(2, isqrt(q) + 1))}
    for P in (sorted(Q), list(range(1, 73))):
        for T in (range(1, 159), range(2, 159, 2), range(25, 35), {7}):
            for d in [j for j in (1, 2, 7, 8, 18, 32, 50, 72) if j <= len(P)]:
                check(P, Q, T, d)
                cases += 1
    print(f"{cases} target-set and dimension checks passed")


if __name__ == "__main__":
    main()
