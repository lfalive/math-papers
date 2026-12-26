"""Directed enclosure of the Gaussian quadratic P2 sieve constant.

Here x is the number-of-parameters scale, X=x^2 bounds the value norm.
Each entry is an integer in units 1/S. No estimates of exponential sums
are tested by this script. Run with python -B TwoFactorBounds.py.
"""

K = 100_000
S = 10**14
D = K // 4
A = K * 1082 // 1000
TAIL = K // 2000


def ceil_ratio(n, d):
    if n < 0 or d <= 0:
        raise ArithmeticError((n, d))
    return (n + d - 1) // d


def sieve_functions(upper):
    """Enclose f_*(i/D) and F_*(i/D) by their delay recursions."""
    f = [0] * (A + 1)
    F = [2 * S] * (A + 1)
    divide = ceil_ratio if upper else int.__floordiv__
    for i in range(2 * D, A):
        num = i - D + int(upper)
        den = i - D + int(not upper)
        f[i + 1] = f[i] + divide(F[num], den)
        F[i + 1] = F[i] + divide(f[num], den)
    return f, F


def bounds():
    # An exponent u >= 1-1/2000 contributes at most 1/2000,
    # and the product norm x^2 allows at most two such factors.
    f, _ = sieve_functions(False)
    _, F = sieve_functions(True)
    base = (K - 2 * TAIL) * f[A] // A
    cost = 0
    for i in range(D, K - TAIL):
        # Integrate (1-u) F_*((a-u)/d)/(u(a-u)) over a cell
        # of length 1/K, taking an upper bound on every factor.
        cost += ceil_ratio((K - i) * F[A - i], i * (A - i - 1))
    return base, cost


if __name__ == "__main__":
    positive, negative = bounds()
    print("mesh", K, "scale", S, "base >=", positive, "cost <=", negative)
    print("P2 margin >=", positive - negative, "/", S)
    if (positive - negative) * 200 <= S:
        raise ArithmeticError("insufficient sieve gap")
    if 7 * 1000 + 12 * 83 >= 8 * 1000:
        raise ArithmeticError("dispersion exponent is too large")
