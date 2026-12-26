"""Integer checks for the marked-row inequality for WoW II 389a."""
from fractions import Fraction
from functools import lru_cache
from math import comb


# Entries are the scale, cost coefficient, weak-row coefficient, prices on
# (2,3), (2,4), (2,5), (3,4), (3,5), (4,5), and lower bounds for d=3,...,10.
CUT = (288, 140, 70, (303, 338, 583, 70, 264, 142),
       (-528, -286, 72, 142, 212, 264, 303, 303))
WEAK = (812, 210, 0, (336, 588, 770, 70, 238, 140),
        (-441, -336, -140, 94, 168, 238, 294, 350))


@lru_cache(None)
def chance(i, j, k):
    if i:
        return Fraction(0)
    # Integral of x^(2j) (3 x^2 - 2 x^3)^k over [0,1].
    return sum(Fraction(comb(k, a) * 3**(k - a) * (-2)**a, 2*(j+k)+a+1)
               for a in range(k+1))


def score(table, d, t, i, j, k):
    scale, c, bonus, prices, _ = table
    price = dict(zip(((2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)), prices))
    level = min(t, 5)
    s = d-t
    ell = i+j+k
    h = t-ell
    cost = scale * (s if table == CUT else int(t == 2))
    for b, count in enumerate((i, j, k, h), 2):
        if b < level:
            cost += count * price[b, level]
        if b > level:
            cost -= count * price[level, b]
    if level == 5:
        cost -= 2*c
        if ell >= 2:
            cost -= i*bonus
    if h > 0:
        credit = c*(h-1+int(s > 0))
        credit += bonus*(int(t == 2)-int(t >= 5 and s == 1))
        assert credit >= 0
        cost += chance(i, j, k) * credit
    return cost


def verify(table):
    scale, c, bonus, prices, f = table
    assert c > 0 and 0 <= 2*bonus <= c
    assert len(f) == 8 and tuple(sorted(f)) == f
    assert 11*min(prices[2]-bonus, prices[4], prices[5])-2*c >= f[-1]
    count = 0
    for d in range(3, 11):
        for t in range(d//2+1, d+1):
            for i in range(t+1):
                if d-t >= 2 and i == 0:
                    continue
                for j in range(t-i+1):
                    for k in range(t-i-j+1):
                        assert score(table, d, t, i, j, k) >= f[d-3]
                        count += 1
    assert count == 2307
    print("local inequalities:", count, "total/scale:", Fraction(sum(f), scale))
    return Fraction(sum(f), scale)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert verify(CUT) / 2 == Fraction(241, 288)
    assert verify(WEAK) == Fraction(227, 812)
