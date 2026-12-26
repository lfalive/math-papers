"""Exact arithmetic for Appendix E, independent of the Lean evaluator."""

from math import comb
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Do not disable assertions")

SRC = Path(__file__).resolve().parent.parent / "lean"
P = 10**6
S = 10**10
INITIAL = 6322573143


def vector(file, key, width, length):
    code = (SRC / file).read_text("utf-8")
    match = re.search(r"^def " + key + r" .*?:= digit " + str(width) + r" (\d+)", code, re.M)
    assert match
    data = int(match[1])
    base = 10**width
    return [data // base**i % base for i in range(length)]


B0, B1 = (vector("Profile389.lean", k, 11, 24) for k in ("B0", "B1"))
wt, cap, first, second, credit = (
    vector("PressureNum389.lean", k, 7, 18) for k in ("wt", "cap", "first", "second", "credit")
)


def price(z, d):
    total = z * INITIAL * P**d
    for k in range(d+1):
        j = min(23, k)
        charge = (P-z)*B0[j] + z*B1[j]
        total += comb(d, k) * z**k * (P-z)**(d-k) * charge
    return -(-total // (S * P**d))


def interpolate():
    assert min(wt[5:]) >= 216972
    checked = 0
    for d in range(3, 18):
        assert cap[d] < 4*min(wt[3:5])
        for x in range(4):
            for y in range(4):
                remain = cap[d] - x*wt[3] - y*wt[4]
                if remain < 0 or (x and wt[d] > cap[3]) or (y and wt[d] > cap[4]):
                    continue
                h = max(0, d-3*x-4*y-remain//216972)
                t = min(2*P, h*wt[d])
                assert first[d] <= second[d] and (d not in (5, 6) or t >= P)
                value = min(P, t)*first[d] + max(t-P, 0)*(second[d]-first[d])
                assert P*credit[d] <= value + P*(1012*x+2219*y)
                checked += 1
    print("Verified interpolation on", checked, "admissible rows.")


def budgets():
    b = {d: price(527**2, d) - (credit[d] if d <= 17 else 0) for d in range(3, 59)}
    for j, t, a in [(44, 177102, 6087601), (50, 176297, 6125526), (55, 175977, 6142405)]:
        assert all(r >= t if d < j+3 else r <= t for d, r in b.items())
        assert sum(max(0, v-t) for v in b.values()) + 1012 + 2219 + 17932 == a
    assert 56*175977 + 6142405 == 15997117
    assert 52*176297 + 6125526 - 15*P == 292970
    loss = {d: b[d] + 3*176297 for d in range(3, 16)}
    assert loss[3] == 1438410 and loss[3]*204 > 292970*1000
    for m, last in ((2, 15), (3, 14), (4, 7)):
        assert min(loss[d] for d in range(3, last+1)) > m*292970
    print("Verified three price schedules and the deficits at quartile 15.")


def limits():
    inputs = [(572500, 9), (528000, 12), (484500, 15), (450500, 18),
              (420000, 22), (394000, 26), (369500, 30), (349000, 34), (330000, 39)]
    bounds = [(9868, 2621), (12631, 2893), (15659, 3177), (18955, 3437),
              (22519, 3712), (26350, 3973), (30447, 4246), (34812, 4503),
              (39443, 4771), (44677, 5646), (50338, 5672)]
    for q, (s, ell) in enumerate(bounds, start=5):
        if q < 14:
            z, j = inputs[q-5]
            t = price(z, 3+j)
            top = sum(price(z, d) for d in range(3, j+3))
            assert top < q*P
            b = top-j*t
        else:
            t, b = (177102, 6087601) if q == 14 else (176297, 6125526)
        assert s*t < 1000*(P*q-b) and ell*t <= 1000*P
    print("Verified the joint bounds for 5 through 15.")


if __name__ == "__main__":
    interpolate()
    budgets()
    limits()
