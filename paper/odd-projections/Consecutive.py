"""Count losses by interval records and check the example in Section 9."""
from collections import Counter
from examples import planar, ratios
from itertools import combinations, product


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def sets(n):
    for j in range(1, n+1):
        yield from combinations(range(n), j)


def records(k):
    return Counter((v-u, tuple(h-u for h in k if u < h < v))
                   for u, v in combinations(k, 2))


def count(a, k, r, mult):
    levels = {x+r*h for h in k for x in a}
    loss = 0
    for (d, t), m in mult.items():
        visible = sum(x-r*d in a and all(x-r*j not in a for j in t) for x in a)
        loss += m * visible
    check(loss + len(levels) == len(a)*len(k), (a, k, r, loss))
    return len(levels)


def example():
    k = (0, 1, 2, 3, 6, 7)
    m = records(k)
    short = {w: m[w] for w in m if w[0] <= 3}
    check(short == {(1, ()): 4, (2, (1,)): 2, (3, (1, 2)): 1, (3, ()): 1}, short)
    # Multiply the coordinates of the base and the slope by four.
    p = set(product((-6, 6), (-2, 2)))
    p.update({(x, 0) for x in (-20, -16, -4, 16, 20)})
    p.update({(0, y) for y in (-1, 1, 4)})
    matched = {s for (s, _), (_, w) in planar(p).items() if w & ratios(k)}
    check(matched == {0, 1, None}, matched)
    a = {x+11*y for x, y in p}
    check(len(p) == 12 and len(a) == 10, (p, a))
    check(min(a) == -28 and max(a) == 44 and 20 in a, a)
    levels = count(a, k, 24, m)
    check(levels == 45, levels)
    print("Section 9. Three matching directions and", levels, "levels.")


if __name__ == "__main__":
    example()
    tests = 0
    for heights in sets(8):
        mult = records(heights)
        for base in sets(6):
            for slope in (-2, -1, 0, 1, 2):
                count(set(base), heights, slope, mult)
                tests += 1
    print(tests, "exact comparisons of the consecutive-pair identity.")
