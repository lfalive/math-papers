"""Outward integer enclosures of the maximal quadratic median.
The moving left edge only discards information. Missing nonnegative
entries are bounded by one in the upper recurrence and zero in the lower.
Requires NumPy with int64. Run without Python's -O option.
"""
from fractions import Fraction as Q
from math import isqrt
import numpy as np


def odd_primes(z):
    keep = bytearray(b'\1') * (z + 1)
    for p in range(2, isqrt(z) + 1):
        if keep[p]:
            keep[p*p::p] = bytes((z - p*p)//p + 1)
    return [p for p in range(3, z+1, 2) if keep[p]]


def logs(num, den):
    t = Q(num-den, num+den)
    assert 0 < t < 1
    a = sum(2*t**k/k for k in range(1, 51, 2))
    return a, a + 2*t**51/(51*(1-t*t))


def weight(p, scale):
    # t=1/(2p-3), 2t < log((1+t)/(1-t)) < 2t/(1-t^2).
    d = 2*p-3
    if 2*scale//d == 2*scale*d//(d*d-1):
        return 2*scale//d
    a, b = logs(p-1, p-2)
    assert int(a*scale) == int(b*scale)
    return int(a*scale)


def enclose(z, scale, left, right, spread=28):
    assert z % 2 == 1 and 3 <= z <= 10**8 and scale % (z-1) == 0
    assert 0 < left < right <= scale
    # Multiplying a difference by two and adding p keeps every
    # intermediate strictly between -2^63 and 2^63.
    unit = 1 << 59
    upper = np.full(right+1, unit, dtype=np.int64)
    lower = upper.copy()
    start = 0
    primes = odd_primes(z)
    for p in primes:
        w = weight(p, scale)
        new_start = max(0, left - spread*scale//(p-1))
        skip = new_start - start
        def add(prev, step, upwards):
            a = prev[skip:]
            cut = min(a.size, max(0, step-skip))
            b = np.empty_like(a)
            # The unknown earlier indices are in [0,start). Negative
            # indices are always zero. Indices at least start were saved.
            b[:cut] = unit if upwards else 0
            b[:min(cut, max(0, step-new_start))] = 0
            if cut < a.size:
                b[cut:] = prev[skip+cut-step : prev.size-step]
            np.subtract(b, a, out=b)
            b *= 2
            if upwards:
                b += p-1
            b //= p
            b += a
            return b
        upper = add(upper, w, True)
        lower = add(lower, w+1, False)
        start = new_start
    # Upper ignores the independent positive tail. For the lower
    # CDF use P(tail > (j+2)/(z-1)) <= (3/8)^j.
    def high(i):
        return int(upper[i-start])
    def low(i):
        total = 0
        for j in range(1, 41):
            k = i - (j+2)*(scale//(z-1))
            if k < start:
                break
            total += 5 * 3**(j-1) * 8**(40-j) * int(lower[k-start])
        return total
    # Monotonicity of the approximate arrays is unnecessary.
    ls = max(i for i in range(left, right+1) if 2*high(i) < unit)
    rs = min(i for i in range(left, right+1) if 2*low(i) > unit*8**40)
    assert ls < rs
    def side(n, which):
        return logs(n, 100000000)[which] * scale
    def threshold(yes):
        a, b = 200000000, 220000000
        assert yes(a) and not yes(b)
        while b-a > 1:
            c = (a+b)//2
            if yes(c):
                a = c
            else:
                b = c
        return a
    lo = threshold(lambda n: side(n, 1) < ls)
    hi = threshold(lambda n: side(n, 0) <= rs) + 1
    assert side(hi, 0) > rs
    print(len(primes), "odd primes")
    print("log bounds", ls, rs, "over", scale)
    print("lower log index, upper CDF numerator", high(ls), "over", unit)
    print("upper log index, lower CDF numerator", low(rs), "over", unit*8**40)
    print("product bounds", lo, hi, "over one hundred million")
    return lo, hi


if __name__ == "__main__":
    enclose(20000001, 80000000, 61119840, 61120000, 17)
