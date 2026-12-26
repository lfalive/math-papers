"""Check Section 4 with exact fractions.  --grid adds a finite test of Theorem 3."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def require(ok, message):
    if not ok:
        raise ValueError(message)


def line(a, b):
    # Canonical line with equation y = slope*x + intercept, or x = intercept.
    if a[0] == b[0]:
        return None, a[0]
    slope = F(b[1] - a[1], b[0] - a[0])
    return slope, a[1] - slope * a[0]


def ratios(values):
    return {F(min(b - a, c - b), c - a) for a, b, c in combinations(sorted(values), 3)}


def planar(points):
    # An even-sized set has even projections off the finite set of secant normals.
    require(len(points) % 2 == 0, "odd number of points")
    lines = defaultdict(set)
    for a, b in combinations(points, 2):
        lines[line(a, b)].update((a, b))
    for m in {m for m, _ in lines}:
        levels = {x if m is None else y - m*x for x, y in points}
        require(len(levels) % 2 == 0, ("odd projection", m))
    return {key: (len(row), ratios({p[int(key[0] is None)] for p in row}))
            for key, row in lines.items() if len(row) >= 3}


def examples():
    seed = {(0, -1), (3, -1), (-4, 0), (0, 0), (6, 0), (-1, 1), (2, 1), (0, 2)}
    require(planar(seed) == {(0, 0): (3, {F(2, 5)}), (None, 0): (3, {F(1, 3)})},
            "eight-point base")
    rows = defaultdict(set)
    for x, y in seed:
        rows[x + y].add(x - 5*y)
    require(rows == {-4: {-4}, -1: {5}, 0: {-6, 0}, 2: {-10, 8}, 3: {-3}, 6: {6}},
            "change of coordinates")
    require(Counter(b-a for row in rows.values()
                    for a, b in combinations(sorted(row), 2)) == {6: 1, 18: 1},
            "horizontal gaps")
    points = {(i*F(3, 2), j*F(1, 2)) for i, j in product((-1, 1), repeat=2)}
    points.update({(5, 0), (-5, 0), (4, 0), (-4, 0), (-1, 0),
                   (0, F(1, 4)), (0, -F(1, 4)), (0, 1)})
    table = planar(points)
    require(table == {(0, 0): (5, {F(r) for r in "1/10 1/9 1/6 1/4 1/3 3/8 2/5 4/9".split()}),
                      (1, 1): (3, {F(1, 3)}), (None, 0): (3, {F(2, 5)})},
            "twelve-point base")
    heights = {0, 1, 3, 4}
    require(ratios(heights) == {F(1, 3), F(1, 4)}, "height ratios")
    require({m for (m, _), (_, rs) in table.items() if rs & ratios(heights)} == {0, 1},
            "matching directions")
    levels = {k-x-y for x, y in points for k in heights}
    require(len(levels) == 23, "odd projection")
    print("Section 4 OK. Both bases all-even. The 48-point stack has 23 levels under k-x-y.")


def direction(x, y):
    g = gcd(x, y)
    if (x, y) < (0, 0):
        g = -g
    return x//g, y//g


def grid():
    # Directly compare both conditions of Theorem 3 without using its proof.
    ntests = ncross = 0
    pts = list(product(range(4), repeat=2))
    for mask in range(1 << len(pts)):
        p = [z for i, z in enumerate(pts) if mask & (1 << i)]
        if len(p) < 3:
            continue
        a, b = p[:2]
        if all((b[0]-a[0])*(v-a[1]) == (b[1]-a[1])*(u-a[0]) for u, v in p):
            continue
        ntests += 1
        odd, ap, points = set(), set(), set(p)
        for (x, y), (u, v) in combinations(p, 2):
            odd.symmetric_difference_update({(u-x, v-y)})
            if (2*u-x, 2*v-y) in points:
                ap.add(direction(u-x, v-y))
        lhs = len(ap | {direction(dx, dy) for dx, dy in odd}) <= 2
        # The lexicographically opposite extreme points determine twice the centre.
        cx, cy = (p[0][i] + p[-1][i] for i in (0, 1))
        rhs = (all((cx-x, cy-y) in points for x, y in p)
               and len({direction(2*x-cx, 2*y-cy) for x, y in p
                        if (2*x, 2*y) != (cx, cy)}) <= 2)
        require(lhs == rhs, ("grid disagreement", p))
        ncross += int(rhs)
    print(f"Theorem 3 finite check OK. {ntests} noncollinear subsets of the 4x4 grid, {ncross} satisfying both.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true")
    args = parser.parse_args()
    examples()
    if args.grid:
        grid()
