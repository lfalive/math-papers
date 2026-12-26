"""Small direct checks for Appendix D, independent of the tabulated fees."""
from fractions import Fraction
from math import comb


def trials(d):
    """(mate indicator, number of fair bits left after conditioning)."""
    for j in range((d+1)//2):
        loose = d-1-2*j
        yield True, loose
        if loose:
            yield False, loose-1
        if j:
            yield False, loose


def comparisons():
    return sum(comb(min(u, v)+2, 2)
               for d in range(3, 12) for e in range(d, 12)
               for mate, u in trials(d) for other, v in trials(e)
               if mate == other)


def rootless(a, n, s):
    # With two low vertices included, at most a-2 degree-two vertices
    # remain. Every larger degree occurs at most twice.
    N = n-2
    lower = [2]*(a-2) + [3+i//2 for i in range(n-a)]
    failures = sum(comb(N-1-d, s) + d*comb(N-1-d, s-1) for d in lower)
    return 2+s+Fraction(failures, comb(N, s))


if __name__ == "__main__":
    if comparisons() != 16481:
        raise ValueError("endpoint count")
    print(comparisons(), "endpoint comparisons")
    fees = [7027404485, 6010923513, 5299228870, 4804063037, 4469362585,
            4248492767, 4103950586, 4010351460, 4010302239, 4000000000]
    if sum(fees[:8]) != 39973777303 or fees != sorted(fees, reverse=True):
        raise ValueError("price sum")
    print(sum(fees[:8]), "units for degrees three to ten")
    for a in range(2, 5):
        for n in range(16+3*a, 15+4*a):
            s = a+5
            cost = rootless(a, n, s)
            if cost >= 8+2*a:
                raise ValueError((a, n, cost))
            print("a, n, s:", a, n, s, "upper bound", cost)
