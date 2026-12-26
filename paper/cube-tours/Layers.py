"""Nested multiaffine tests for the long jumps in dimension 13.

Only the integer rows of layers.txt and standard Python are required.
Every cardinality, including the one-point set, is covered by the
quadratic maximization below.
"""
from fractions import Fraction
from math import comb
from pathlib import Path

from Cube14 import D, check, require

d = 13
S = 10**20


def layer_sum(path=None):
    if path is None:
        path = Path(__file__).with_name("layers.txt")
    rows = [list(map(int, line.split())) for line in path.read_text("ascii").splitlines()]
    require([r[0] for r in rows] == list(range(6528, 4399, -16)), "thresholds")
    total = tests = 0
    previous = 6536
    for j, (i, *row) in enumerate(rows):
        _, count = check(i, row, d)
        tests += count
        later = rows[j+1][1:] if j+1 < len(rows) else [0]*(d+1)
        diff = [v-w for v, w in zip(row, later)]
        require(diff[0] > 0 and min(diff) >= 0, ("monotonicity", i))
        a = D**d * diff[0]
        b = D**d * sum(comb(d, k)*diff[k] for k in range(1, d+1))
        gain = (previous**d-i**d)*S
        # For n>=2 the successive difference z(n+1)-z(n) is
        # b+gain-2an. Its sign changes at most once.
        n = max(2, 1+(b+gain)//(2*a))
        peak = n*b+(n-2)*gain-a*n*(n-1)
        total += max(b, peak)
        previous = i
    result = Fraction(total, S*D**d)
    require(result < Fraction(588480, 10**6), "cost above 0.55")
    print("Nested bounds:", len(rows), "rows,", tests, "tests.")
    return result


if __name__ == "__main__":
    print("Upper bound:", layer_sum())
