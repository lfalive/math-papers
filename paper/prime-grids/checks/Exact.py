"""Small independent checks using integer and rational arithmetic only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm


def require(test, *witness):
    if not test:
        raise ArithmeticError(witness)


def mu(n):
    k = 1
    for p in range(2, n + 1):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            k = -k
    return k


def phi(n):
    return sum(gcd(x, n) == 1 for x in range(n))


def ram(q, x):
    return sum(d * mu(q // d) for d in range(1, q + 1) if q % d == 0 and x % d == 0)


def char(t, x):
    """Quadratic character on the 4-part and on an optional odd prime t."""
    sign = (-1) ** ((x % 4) // 2)
    if t == 1:
        return sign
    if x % t == 0:
        return 0
    return sign * (1 if pow(x, t // 2, t) == 1 else -1)


def weight(t, x, c):
    return F(t, phi(t)) * (gcd(x, t) == 1) * (1 - c * char(t, x))


def model(B, t, b, cutoff, c):
    ds = [d for d in range(1, cutoff + 1) if mu(d) and gcd(d, B * t) == 1]
    period = lcm(t, *ds)
    return [weight(t, x, c) * sum(F(mu(d) * ram(d, x), phi(d)) for d in ds)
            for x in range(b, b + B * period, B)]


def projections():
    cases = 0
    for B, t, b, c in product((8, 24, 40), (1, 3, 5, 7), (1, 3, 7), (F(0), F(3, 5))):
        if gcd(B, t) != 1 or gcd(B, b) != 1:
            continue
        a = model(B, t, b, 10, c)
        for q in range(1, 11):
            period = lcm(q, len(a))
            errors = []
            for j in range(q):
                x = b + B * j
                measured = F(q, period) * sum(a[u % len(a)] for u in range(j, period, q))
                predicted = F(q * phi(B), phi(B * q)) * (gcd(x, q) == 1)
                predicted *= 1 - (c * char(t, x) if q % t == 0 else 0)
                errors.append(measured - predicted)
            # The primitive projection has integral kernel c_q(j-i).
            for i in range(q):
                require(sum(x * ram(q, i - j) for j, x in enumerate(errors)) == 0, B, t, b, c, q, i)
                cases += 1
    return cases


def diagonal():
    cases = 0
    for B, t, b, c in product((8, 24, 40), (1, 3, 5, 7), (1, 3, 7), (1, 3, 7)):
        if gcd(B, t) != 1 or gcd(B, b * c) != 1:
            continue
        a = model(B, t, b, 10, F(3, 5))
        z = model(B, t, c, 10, F(2, 7))
        for j in range(len(a)):
            n = b + c + B * j
            actual = sum(x * z[(j - i) % len(z)] for i, x in enumerate(a)) / len(a)
            local = sum(weight(t, x, F(3, 5)) * weight(t, n - x, F(2, 7))
                        for x in range(b, b + B * t, B)) / t
            series = sum(F(mu(d) ** 2 * ram(d, n), phi(d) ** 2)
                         for d in range(1, 11) if gcd(d, B * t) == 1)
            require(actual == local * series, B, t, b, c, j)
            cases += 1
    return cases


def shifts():
    cases = 0
    for B in range(1, 33):
        for alpha in sorted({F(i, j) for j in range(1, 10) for i in range(j)}):
            qs = Counter()
            for h in range(B):
                y = alpha + h
                q = next(q for q in range(1, 3 * B + 1)
                         if abs(q * y - B * round(q * y / B)) <= F(1, 3))
                qs[q] += 1
            require(all(count <= gcd(q, B) for q, count in qs.items()), B, alpha)
            for P in (1, 2, 3, 7):
                values = [(gcd(q, B), q // gcd(q, B)) for q in qs.elements()]
                actual = sum((F(1, 5) + F(1, d * max(P, m))) ** 2 for d, m in values)
                limit = F(2 * B, 25) + F(8, P) * sum(F(1, d) for d in range(1, B + 1) if B % d == 0)
                require(actual <= limit, B, alpha, P)
                cases += 1
    return cases


if __name__ == "__main__":
    print("Primitive projections", projections())
    print("Diagonal identities", diagonal())
    print("Shifted denominator bounds", shifts())
