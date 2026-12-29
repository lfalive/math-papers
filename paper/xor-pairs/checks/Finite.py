"""Check the pair-distance criteria on subsets of the four-dimensional cube.

Python 3.10 or newer. The search uses one member of each translation
class and weights it by the number of distinct translates. No Lean files
or precomputed distances are read.
"""
from collections import Counter
from itertools import permutations

V = range(16)


def require(h, details):
    if not h:
        raise ValueError(details)


def translates(a):
    return {tuple(sorted(x ^ t for x in a)) for t in V}


def rank(rows):
    pivots = {}
    for r in rows:
        while r:
            j = r.bit_length() - 1
            if j not in pivots:
                pivots[j] = r
                break
            r ^= pivots[j]
    return len(pivots)


def criteria(a):
    """Return period set, binary Sidon test, square obstruction and cut test."""
    periods = {d for d in V if all(x ^ d in a for x in a)}
    sidon, obstruction = True, None
    for r, s in permutations(range(1, 16), 2):
        c = {x for x in a if {x ^ r, x ^ s, x ^ r ^ s} <= a}
        if not c:
            continue
        sidon = False
        if all((x ^ r in a or x ^ s in a)
               and (x ^ r not in a or (x ^ s in a) == (x ^ r ^ s in a))
               for x in a):
            obstruction = r, s, min(c)
            break
    rows = (sum(1 << x for x in a if x ^ d in a) for d in range(1, 16))
    odd_cuts = rank(rows) == len(a) - 1
    return periods, sidon, obstruction, odd_cuts


def distances(a):
    """Breadth-first search using only the definition of a colour move."""
    pairs = list(permutations(sorted(a), 2))
    index = {p: i for i, p in enumerate(pairs)}
    table = {(x, d): x ^ d if x ^ d in a else x for d in V for x in a}
    adj = []
    for x, y in pairs:
        positions = {index[table[x, d], table[y, d]] for d in V}
        adj.append(sum(1 << i for i in positions))
    for j, p in enumerate(pairs):
        seen, front = 0, 1 << j
        layers = []
        while front:
            layers.append(front)
            seen |= front
            nxt = 0
            while front:
                bit = front & -front
                nxt |= adj[bit.bit_length() - 1]
                front ^= bit
            front = nxt & ~seen
        yield p, index, layers, seen


def check(a):
    periods, sidon, obstruction, cuts = criteria(a)
    losses = [sum(x ^ d not in a for x in a) for d in V]
    strict = all(losses[r ^ s] < losses[r] + losses[s]
                 for r, s in permutations(range(1, 16), 2)
                 if losses[r ^ s] < len(a))
    require(strict == (not obstruction), (a, "overlap criterion"))
    require(not cuts or not obstruction, (a, "cut condition"))
    require(len(a) % 2 == 0 or cuts, (a, "odd order"))
    require(len(a) <= 2 or periods == {0} or obstruction, (a, "missing obstruction"))
    if obstruction:
        r, s, x = obstruction
        source, target = (x, x ^ r), (x ^ r, x ^ r ^ s)
    reached, diameter = True, 0
    by_mask = {}
    for (x, y), index, layers, seen in distances(a):
        d = x ^ y
        if d not in by_mask:
            by_mask[d] = sum(1 << i for (z, t), i in index.items()
                             if d == z ^ t or (d not in periods and z ^ t not in periods))
        require(seen == by_mask[d], (a, "orbit of", (x, y)))
        reached &= seen.bit_count() == len(index)
        diameter = max(diameter, len(layers) - 1)
        if obstruction and (x, y) == source:
            require(all((layer >> index[target]) & 1 == 0 for layer in layers[:4]),
                    (a, "obstructed route", source, target))
    require(diameter <= 4, (a, diameter))
    require(reached == (len(a) == 2 or periods == {0}), (a, "connectivity"))
    require((reached and diameter <= 2) == sidon, (a, "two moves"))
    require((reached and diameter <= 3) == (not obstruction), (a, "three moves"))
    return (diameter if reached else 0), cuts


def main():
    classes, counts = 0, Counter()
    for mask in range(1, 1 << 16, 2):
        a = tuple(x for x in V if (mask >> x) & 1)
        if len(a) < 2:
            continue
        orbit = translates(a)
        if a != min(orbit):
            continue
        classes += 1
        result = check(set(a))
        counts[result] += len(orbit)
    require(sum(counts.values()) == 2**16 - 17, counts)
    print(f"{classes} translation classes, {sum(counts.values())} subsets.")
    print("Diameter (0 means disconnected), odd cuts, subsets")
    for key in sorted(counts):
        print(*key, counts[key])


if __name__ == "__main__":
    main()
