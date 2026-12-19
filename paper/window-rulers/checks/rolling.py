"""Finite checks for Sections 17–22. Run with Python 3.10+ and assertions."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod


def products():
    """Check the averaging and flattening inequalities by ordered enumeration."""
    pool, length = (3, 5, 7, 11), 3
    samples = [prod(v) for v in product(pool, repeat=length)]
    moduli = (37, 41, 43, 47, 53, 59, 61)
    assert max(samples) < min(moduli) ** 2
    assert max(Counter(samples).values()) <= factorial(length)
    assert all(sum((a-b) % p == 0 for p in moduli) <= 1
               for a, b in product(samples, repeat=2) if a != b)
    best = len(samples) ** 2
    for p in moduli:
        collisions = sum((a-b) % p == 0 for a, b in product(samples, repeat=2))
        values = Counter(a*b % p for a, b in product(samples, repeat=2))
        assert 0 not in values and max(values.values()) <= collisions
        best = min(best, max(values.values()))
    assert best * len(moduli) <= len(samples) * (
        factorial(length) * len(moduli) + len(samples))
    # Both overlapping prime strings enter the ratio. Check every transition.
    count = 0
    p = 211
    for a, b in product(product(pool, repeat=length+1), repeat=2):
        left = prod(a[:-1])*prod(b[:-1]) % p
        right = prod(a[1:])*prod(b[1:]) % p
        assert (left*a[-1]*b[-1] - right*a[0]*b[0]) % p == 0
        count += 1
    return count


def triples():
    """Count preimages before imposing the slope exclusions."""
    p = 7
    leading = [a*b % p for a, b in product((2, 3, 5), repeat=2)]
    offsets = list(product(range(p), repeat=2))
    # In one block only the leading coefficient need be nonuniform.
    counts = Counter(tuple((a*x*x+b*x+c) % p for x in (1, 3, 5))
                     for a in leading for b, c in offsets)
    assert max(counts.values()) == max(Counter(leading).values())
    # In the two-block case even identical leading coefficients are allowed.
    total = sum(counts.values())
    for a, d in product(set(leading), repeat=2):
        counts = Counter(((a+b+c) % p, (9*a+3*b+c) % p, (25*d+5*e+f) % p)
                         for (b, c), (e, f) in product(offsets, repeat=2))
        assert len(counts) == p**3 and set(counts.values()) == {p}
        total += sum(counts.values())
    return total


def inspect(centres, labels, blocks, quadratics, p, compressed=False):
    """Test signed recovery with repeated positions and binary multiplicities."""
    rows = range(len(centres))
    values, tags = [], []
    for r, j in zip(labels, blocks):
        a, b, c = quadratics[j]
        value = (a*r*r+b*r+c) % p
        values.append(value)
        tags.append(32*value+6*(j % 2)+r % 2)
    assert len(set(tags)) == len(tags)
    # The edge target is a CRT injection. Test its unique short lifts too.
    primes = (17, 19, 23, 29)
    Q = prod(primes)
    assert Q > 200*p
    D, m = Q*13, Q*Q*13
    multiplier = sum((m//q)*pow(m//(q*q), -1, q) for q in primes) % m
    projected = [(multiplier*z) % m for z in tags]
    assert all(f % D == 0 and all((f-q*z) % (q*q) == 0 for q in primes)
               for f, z in zip(projected, tags))
    inverse = pow(multiplier//D, -1, Q)
    signatures = set()
    for (i, s), (j, t) in combinations_with_replacement(product(rows, (-1, 1)), 2):
        key = (centres[i]+centres[j], s+t, (s*projected[i]+t*projected[j]) % m)
        assert key not in signatures
        signatures.add(key)
    multiplicities, lifts = Counter(), {}
    for i, j in permutations(rows, 2):
        for s, t in product((-1, 1), repeat=2):
            low = (projected[i]+s*projected[j]) % m
            lift = (low//D*inverse+Q//2) % Q-Q//2
            assert lift == tags[i]+s*tags[j] and abs(lift) < 64*p
            u = centres[i]+t*centres[j]
            v = (labels[i]+t*labels[j]) % p
            if compressed:
                lifts.setdefault((t, u), set()).add(v)
            w = (values[i]+s*values[j]) % p
            key = (blocks[i], blocks[j], s, t, v, w)
            multiplicities[key] += 1
            assert multiplicities[key] <= (2 if blocks[i] == blocks[j] else 1)
    if compressed:
        assert max(map(len, lifts.values())) <= 2
    return len(signatures), sum(multiplicities.values())


def boundaries():
    """Exercise a wrap in the centre labels and both block parities."""
    centres = (-4, -3, -1, 0, 1, 3)
    ell, p = 9, 211
    labels = tuple(1+u % ell for u in centres)
    totals = [0, 0]
    for a, d in ((1, 1), (5*7, 3*5), (3*11, 7*5)):
        for b in range(0, p, 7):
            left = {(a*v+b) % p for v in range(2, 2*ell+1)}
            if 0 in left:
                continue
            forbidden = left | {-x % p for x in left}
            for e in range(0, p, 11):
                right = {(d*v+e) % p for v in range(2, 2*ell+1)}
                if 0 in right or forbidden & right:
                    continue
                polys = ((a, b, e+1), (d, e, b-2))
                for u in (0, 1):
                    groups = (u,)*3 + (1-u,)*3
                    result = inspect(centres, labels, groups, polys if u == 0 else polys[::-1], p)
                    totals = [x+y for x, y in zip(totals, result)]
    assert min(totals) > 0
    return totals


def compression():
    """Use integer rounding with an odd denominator, so there are no ties."""
    p, den = 503, 1009
    centres = tuple(1000003*i-7000001 for i in (0, 1, 2, 4, 5, 6))
    totals = [0, 0]
    for slope in range(1, 65):
        labels = [((2*p*(slope*u+7)+den//2)//den) % (2*p) for u in centres]
        if len({r % p for r in labels}) != len(labels):
            continue
        for a, b, c in ((1, 2, 3), (4, 5, 6), (17, 0, 0)):
            if any((a*(x+y)+b) % p == 0 for x, y in product(labels, repeat=2)):
                continue
            result = inspect(centres, labels, (0,)*len(labels), ((a, b, c),), p, True)
            totals = [x+y for x, y in zip(totals, result)]
    assert min(totals) > 0
    return totals


def graphs():
    """Local ordered costs on four rows, then two overlapping pieces on six."""
    pairs = list(combinations(range(4), 2))
    cap = 2
    pieces = []
    for weights in product(range(4), repeat=len(pairs)):
        # Up to two ordinary exclusions and one extra exclusion per neighbour.
        cost = {}
        for (i, j), z in zip(pairs, weights):
            cost[i, j] = cost[j, i] = z
        degrees = Counter(i for i, j in cost if cost[i, j])
        forks = sum(d*(d-1) for d in degrees.values())
        penalty = sum(max(0, z-cap)**2 for z in cost.values())
        r = next(r for r in range(1, 6) if r**3 >= forks and r*r >= penalty)
        for mask in range(1, 16):
            active = [i for i in range(4) if mask >> i & 1]
            charge = sum(cost[i, j] for i, j in permutations(active, 2))
            assert charge <= (2*cap+1)*r*len(active)
        pieces.append((cost, r))
    # Pair each profile with a permutation of the profiles in the next piece.
    for i, (left, r) in enumerate(pieces):
        right, s = pieces[(159*i+67) % len(pieces)]
        bound = 2*(2*cap+1)*max(r, s)
        for mask in range(1, 64):
            active = [i for i in range(6) if mask >> i & 1]
            charges = [sum(left.get((x, y), 0)+right.get((x-2, y-2), 0)
                           for y in active) for x in active]
            assert min(charges) <= bound and sum(charges) <= bound*len(active)
    return len(pieces)*15, len(pieces)*63


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Adjacent products", products())
    print("Three-point trials", triples())
    print("Block boundaries (signed pairs, binary tests)", *boundaries())
    print("Compressed labels (signed pairs, binary tests)", *compression())
    print("Local and merged graph profiles with subsets", *graphs())
