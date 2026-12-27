"""Rational check of the finite upper bound for m(1) in the paper."""
from fractions import Fraction as Q
from math import factorial, isqrt, prod

def primes(n):
    return [r for r in range(3, n + 1, 2) if all(r % d for d in range(2, isqrt(r) + 1))]

def lower(x):
    return sum(x**j / factorial(j) for j in range(17))

def inverse(x):
    return 1 / lower(x)

cut = 5000
tau = Q(33, 25)
# The tail over primes r > cut is at least the tail over all integers.
assert 2 * prod(1 - Q(1, (r-1)**2) for r in primes(cut)) * Q(cut-1, cut) > tau
terms = [(tau, Q(1))]
for r in (3, 5):
    terms = [pair for c, h in terms for pair in
             ((c, h * Q(r-1, r)), (c * Q(r-1, r-2), h / r))]
bound = sum(h * inverse(c) * prod(1 - (1 - inverse(c/(r-2))) / r
            for r in primes(199) if r > 5) for c, h in terms) / 2
x = Q(123, 50)
exp_upper = lower(x) + x**17 / factorial(17) / (1 - x/18)
assert bound < Q(8541, 100000) < 1 / exp_upper
print("Verified: m(1) < 0.08541 < exp(-2.46).")
