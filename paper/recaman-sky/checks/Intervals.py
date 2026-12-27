"""Finite upper and lower bounds for the rate in Corollary 6.

The direct enumeration here is exponential. A zero lower bound means
that no cycle with the tested periods has been found.
"""
import argparse
from fractions import Fraction
from itertools import product


def witness(path, t, first):
    """Whether step t has a witness among first,...,t-1."""
    base = path(t) - 1
    area = 1
    for s in range(t-1, first-1, -1):
        level = path(s)
        area += level - base
        if level == base and area == 0:
            return True
    return False


def reach(k):
    result = [0]*(k+1)
    def walk(visited):
        t = len(visited)-1
        y = visited[-1]
        result[t] = max(y, result[t])
        if t == k:
            return
        if y < 2:
            steps = (1, -1)
        else:
            steps = (1,) if witness(visited.__getitem__, t, 0) else (-1,)
        for step in steps:
            visited.append(y+step)
            walk(visited)
            visited.pop()
    for y in range(-k, 1):
        walk([y])
    for j in range(1, k+1):
        result[j] = max(result[j], result[j-1])
    return result


def cycle(word):
    p = len(word)
    values = [0]
    for step in word:
        values.append(values[-1] + step)
    gain = values[-1]
    if gain <= 0:
        return False

    def path(t):
        q, r = divmod(t, p)
        return values[r] + q*gain
    for t, step in enumerate(word):
        if (step == 1) != witness(path, t, t-(2*p+2)*p):
            return False
    return True


def bounds(k):
    r = reach(k)
    lower = Fraction(0)
    upper = Fraction(1)
    for p in range(1, k+1):
        for word in product([-1, 1], repeat=p):
            if cycle(word):
                lower = max(lower, Fraction(sum(word), p))
        upper = min(upper, Fraction(r[p], p))
        if lower > upper:
            raise ArithmeticError('inconsistent bounds')
        yield p, r[p], lower, upper


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', nargs='?', type=int, default=13)
    k = parser.parse_args().k
    if k < 1:
        parser.error('k must be positive')
    print('k  R(k)  lower  upper')
    for data in bounds(k):
        print(*data, flush=True)
