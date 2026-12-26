"""Exact bounded two-irreducible test over Z[sqrt(-5)][[X]].

Input f_0,f_1 in coordinates (x,y). The cost is the smaller constant norm,
including zero. A negative answer is exact at the specified bound only.
Uses trial division and the fixed-linear-coefficient criterion.
"""
import argparse
from math import gcd, isqrt
from Blocks import Z, blocks, divisors, disk, index, profile, solve


def order(n, p):
    if not n:
        raise ValueError('use a separate case for infinite valuation')
    d = 0
    while n % p == 0:
        n //= p
        d += 1
    return d


def split(a, p):
    """Two valuations labelled by roots of -5. Equal entries need no label."""
    j = order(gcd(a.x, a.y), p)
    k = order(a.norm(), p) - j
    if k == j:
        return j, k, None
    # After stripping the content the extra power lies above this root.
    root = -(a.x//p**j)*pow(a.y//p**j, -1, p) % p
    return j, k, root


def local_orders(z, u):
    """(rational prime, k, min(k,d), nonprincipal, root or None)."""
    for p, e in divisors(z.norm()):
        if p in (2, 5):
            yield p, e, min(e, order(u.norm(), p)) if u.norm() else e, p == 2, 0
        elif pow(-5, (p-1)//2, p) != 1:
            k = e//2
            d = min(k, order(gcd(u.x, u.y), p)) if u.norm() else k
            yield p, k, d, False, None
        else:
            j, k, r = split(z, p)
            a, b, s = split(u, p) if u.norm() else (k, k, None)
            if r is None:
                r = s
            if s is not None and r != s:
                a, b = b, a
            bad = p % 5 in (2, 3)
            yield p, k, min(b, k), bad, r
            if j:
                yield p, j, min(a, j), bad, None if r is None else -r % p


def signed_sqrt(z):
    """In the equal-split case z = +/- b^2, since the half-ideal is principal."""
    n = isqrt(z.norm())
    for sign in (1, -1):
        x = isqrt((n + sign*z.x)//2)
        y = isqrt((n - sign*z.x)//10)
        for b in (Z(x, y), Z(x, -y)):
            if b*b == Z(sign)*z:
                return b, Z(sign)
    raise ArithmeticError('missing square root for principal half-ideal')


def equal_split(z, u, p, root):
    b, sign = signed_sqrt(z)
    v = u.quotient(b)
    if v is None:
        raise ArithmeticError('missing divisibility by half-ideal')
    # In the residue equation Y(v-Y) = sign*w, Y must be a local unit.
    if p == 2:
        if v.norm() % 2:
            return Z(1)
        # Both unit classes modulo (2) give v-1.
        for w in (Z(1), Z(0, 1)):
            delta = sign*w - (v-Z(1))
            if delta.x % 2 or delta.y % 2:
                return w
        raise ArithmeticError('no ramified escape')
    # Choose nonsquare discriminant. In F_{p^2} use the quadratic
    # character of the norm; the translates t+sqrt(-5) suffice.
    if root is None:
        t = next(t for t in range(p) if pow((t*t+5) % p, (p-1)//2, p) == p-1)
        nu = Z(t, 1)
    else:
        nu = Z(next(t for t in range(2, p) if pow(t, (p-1)//2, p) == p-1))
    y = sign*(v*v-nu)*Z(pow(4, -1, p))
    return Z(y.x % p, y.y % p)


def quadratic(z, u):
    """Return a valid quadratic coefficient or None if no tail can work."""
    if not profile(z)[0]:
        return None
    rows = list(local_orders(z, u))
    for p, k, d, bad, r in rows:
        if 0 < 2*d < k and (not bad or k % 2 or d % 2 == 0):
            return None
        if 2*d >= k and k % 2 == 0 and (not bad or k % 4 == 0):
            if len(rows) != 1:
                raise ArithmeticError('invalid even exponent in a mixed block')
            return equal_split(z, u, p, r)
    return Z(1)


def zero(z, c):
    """Return (g1,g2) where g=z+g1*X+g2*X^2 and f-g has constant zero."""
    for sigma in (Z(1), Z(-1)):
        u = c-sigma
        if z == Z(0):
            if u.norm() == 1:
                return u, Z(0)
        else:
            w = quadratic(z, u)
            if w is not None:
                return u, w
    return None


def always_zero(z):
    """True iff every possible f_1 allows a zero-cost split."""
    if not profile(z)[0]:
        return False
    if z.norm() % 2:
        return profile(z)[1]
    factors = list(blocks(z))
    return factors[0][1] <= 8 if len(factors) == 1 else factors[0][1] == 1


def bounded(z, c, limit):
    """Return (cost,g_0,g_1,extra_coefficient,degree) or None."""
    if limit < 0:
        raise ValueError('negative norm bound')
    pair = zero(z, c)
    if pair is not None:
        u, w = pair
        return 0, z, u, w, 2
    ans = solve(z, c, limit)
    if ans is None:
        return None
    _, b, u, jump = ans
    return b.norm(), b, u, Z(int(bool(jump))), jump


def ideal_index(*gens):
    """Independent check using 2 by 2 minors of the ideal generators."""
    return gcd(*(index(a, b) for a in gens for b in gens))


def classes(a, b):
    m = index(a, b)
    reps = []
    ids = {}
    for x in range(m):
        for y in range(m):
            t = Z(x, y)
            key = ((a.x*y-a.y*x) % m, (a.x*x+5*a.y*y) % m,
                   (b.x*y-b.y*x) % m, (b.x*x+5*b.y*y) % m)
            if key not in ids:
                ids[key] = len(reps)
                reps.append(t)
    if len(reps) != m:
        raise AssertionError((a, b, m))
    return reps


def check_tail(z, u, w, factors):
    """Independent two-jet obstruction by enumerating actual element factors.

    With I=(a,b), first coefficients F,G modulo I can be adjusted to solve
    bF+aG=u exactly iff u-bF-aG lies in I^2. A prescribed quadratic tail
    could then factor through degree two iff w=FG mod I.
    """
    if not z.norm() or z.norm() == 1:
        raise AssertionError(z)
    forced = False
    for a, b, reps in factors:
        m = len(reps)
        h = (a*a, a*b, b*b)
        hits = set()
        for f in reps:
            for g in reps:
                if ideal_index(*h, u-b*f-a*g) != m*m:
                    continue
                if w is not None and ideal_index(a, b, w-f*g) == m:
                    raise AssertionError(('jet factors', z, u, w, a, b, f, g))
                if w is None:
                    hits.add(next(i for i, t in enumerate(reps)
                                  if ideal_index(a, b, t-f*g) == m))
        if w is None and len(hits) == m:
            forced = True
            break
    if w is None and not forced:
        raise AssertionError(('missing obstruction', z, u))


def self_test():
    checked = blocked = 0
    # Every proper element factorization, up to order and simultaneous negation.
    for z in [a for a in disk(160) if a.norm() > 1 and
              (a.x > 0 or a.x == 0 and a.y > 0)] + [
            Z(27), Z(32), Z(121), Z(0, -25), Z(48, 48),
            Z(2, 1)*Z(2, 1), Z(2, 1)*Z(2, 1)*Z(2, 1), Z(9, 0)]:
        factors = []
        for a in disk(isqrt(z.norm())):
            if a.norm() <= 1 or a.x < 0 or a.x == 0 and a.y < 0:
                continue
            b = z.quotient(a)
            if b is not None:
                factors.append((a, b, classes(a, b)))
        for u in ([Z(0), Z(11), Z(1)] if z == Z(121) else list(disk(8)) + [Z(4), Z(5), Z(6), Z(9), Z(2, 1), Z(2, -1)]):
            w = quadratic(z, u)
            if w is not None and (not w.norm() or index(z, w) != 1):
                raise AssertionError((z, u, w))
            check_tail(z, u, w, factors)
            checked += 1
            blocked += int(w is None)
    for z in disk(1024):
        for u in disk(12):
            if z.norm() > 1:
                # The oriented valuations must recover the ideal index.
                i = 1
                for p, k, d, bad, root in local_orders(z, u):
                    i *= p**(d*(2 if root is None and p not in (2, 5) and
                                       pow(-5, (p-1)//2, p) != 1 else 1))
                if i != index(z, u):
                    raise AssertionError(('oriented valuations', z, u))
            if always_zero(z) and zero(z, u) is None:
                raise AssertionError(('universal', z, u))
    for z, c, want in [(Z(0), Z(0), 0), (Z(0), Z(1), 4), (Z(0), Z(-2), 0),
                       (Z(16), Z(5), 0), (Z(32), Z(5), 5), (Z(32), Z(1), 0),
                       (Z(27), Z(-5, 7), 0), (Z(128, 185), Z(1), 46)]:
        if want and bounded(z, c, want-1) is not None:
            raise AssertionError(('lower bound', z, c))
        ans = bounded(z, c, want)
        if ans is None or ans[0] != want:
            raise AssertionError(('endpoint', z, c, ans))
    print('D5 fixed linear terms', checked, 'blocked', blocked,
          'oriented valuations and cost endpoints PASS')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('z', type=int, nargs='*', help='constant coordinates')
    parser.add_argument('--linear', nargs=2, type=int, default=(0, 0))
    parser.add_argument('--limit', type=int, default=4096)
    parser.add_argument('--test', action='store_true')
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    if len(args.z) != 2 or args.limit < 0:
        parser.error('give two coordinates and a nonnegative norm bound')
    z, c = Z(*args.z), Z(*args.linear)
    print('f_0 =', z, 'f_1 =', c, 'zero cost for all linear terms:', always_zero(z))
    ans = bounded(z, c, args.limit)
    if ans is None:
        print('No splitting of cost <=', args.limit)
        return
    cost, a, u, w, degree = ans
    print('minimum norm of the smaller constant =', cost)
    print('g =', a, '+', u, '* X', f'+ {w} * X^{degree}' if w.norm() else '')
    print('h = f-g, h_0 =', z-a, 'h_1 =', c-u)


if __name__ == '__main__':
    main()
