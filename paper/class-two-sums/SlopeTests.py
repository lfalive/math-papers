"""Build a shortest nonempty list testing all odd D5 fibres up to norm X.

Length is minimized among lists valid for *all* budgets simultaneously.
The CRT coefficients can be large. --balance distributes the constraints
of large primes across bits without increasing the list length. For
even fibres use the same two slopes 5 and sqrt(-5) at every height.
"""
import argparse
from bisect import bisect_right
from math import isqrt
from Blocks import Z, disk, solve
from ZeroCost import always_zero, bounded, zero


def cube_root(n):
    if n < 0:
        raise ValueError('negative norm bound')
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while hi > lo+1:
        mid = (lo+hi)//2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def nonprincipal_primes(n):
    """Underlying rational primes of nonprincipal odd prime ideals."""
    a = bytearray(b'\x01')*(n+1)
    for p in range(2, isqrt(n)+1):
        if a[p]:
            start = p*p
            a[start::p] = bytes(1+(n-start)//p)
    return [p for p in range(3, n+1) if a[p] and p % 20 in (3, 7)]


def coloring(X):
    """Return clique number (at least one) and (p,code0,code1) per prime."""
    n = cube_root(X)
    primes = nonprincipal_primes(n//3)
    k = bisect_right(primes, isqrt(n))
    rows = [(p, 2*i, 2*i+1) for i, p in enumerate(primes[:k])]
    for p in primes[k:]:
        # Large vertices form an independent set. Their neighbours are
        # an initial segment of the small clique. Reuse the first free color.
        col = 2*bisect_right(primes, n//p)
        rows.append((p, col, col))
    omega = max(1, 2*k, rows[k][1]+1 if k < len(rows) else 1)
    return omega, rows


def lifted_root(p):
    """p=3 mod 4, so a square root and its lift are immediate."""
    r = pow(-5, (p+1)//4, p)
    return r - p*((r*r+5)//p * pow(2*r, -1, p) % p)


def build(X, balance=False):
    """Use both roots modulo p² to enforce order exactly one for each bit."""
    omega, rows = coloring(X)
    bits = max(1, (omega-1).bit_length())
    out = [Z(0)]*bits
    periods = [1]*bits
    for p, a, b in rows:
        r = lifted_root(p)
        m = p*p
        indices = range(bits)
        # Large primes with neighbours numbered 0,...,a-1 can use just
        # one high bit at which all neighbours have a zero. Choose the
        # lightest eligible column, using the CRT period as its weight.
        if balance and a == b and a <= 1 << (bits-1):
            index = min(range((a-1).bit_length(), bits), key=periods.__getitem__)
            indices = [index]
            a = b = 1 << index
        for j in indices:
            c = out[j]
            period = periods[j]
            inv = pow(period, -1, m)
            # A sign +/- one plus p has exact order one after subtraction.
            A = p+(1 if a >> j & 1 else -1)
            B = p+(1 if b >> j & 1 else -1)
            x = (A+B)//2
            y = ((A-B)//2 * pow(r, -1, m)) % m
            out[j] = c + Z(period*((x-c.x)*inv % m), period*((y-c.y)*inv % m))
            periods[j] *= m

    def center(x, m):
        return (x+m//2) % m-m//2

    return [Z(center(c.x, m), center(c.y, m)) for c, m in zip(out, periods)]


def self_test():
    for n in [0, 1, 2, 3, 8, 9, 21, 49, 81, 163, 301, 1000]:
        X = n**3
        if cube_root(X) != n or X and cube_root(X-1) != n-1:
            raise AssertionError(('cube root', X))
        omega, rows = coloring(X)
        tests = build(X)
        balanced_tests = build(X, balance=True)
        signed = []
        vertices = []
        for p, a, b in rows:
            r = lifted_root(p)
            m = p*p
            if (r*r+5) % m:
                raise AssertionError(('root', p))
            for y, code in ((r, a), (-r, b)):
                vertices.append((p, code))
                masks = []
                for sign in (-1, 1):
                    mask = 0
                    for j, c in enumerate(balanced_tests):
                        z = c.x+y*c.y-sign
                        if z % p == 0 and z % m:
                            mask |= 1 << j
                    masks.append(mask)
                signed.append(masks)
                for j, c in enumerate(tests):
                    d = c.x+y*c.y-(1 if code >> j & 1 else -1)
                    if d % p or d % m == 0:
                        raise AssertionError(('order', p, y, code, j))
        for i, (p, code) in enumerate(vertices):
            left, right = signed[i]
            for j, (q, _) in enumerate(vertices[:i]):
                if q*p <= n and not (left & signed[j][1] or right & signed[j][0]):
                    raise AssertionError(('unseparated balanced edge', n, p, q))
            if code >= omega or any(q*p <= n and a == code for q, a in vertices[:i]):
                raise AssertionError(('collision', n, p, code))
        # In sorted order the largest possible clique of any size is
        # obtained by taking the smallest vertices.
        check = max([1]+[i+1 for i in range(1, len(vertices))
                         if vertices[i][0]*vertices[i-1][0] <= n])
        if check != omega or len(tests) != max(1, (check-1).bit_length()):
            raise AssertionError(('length', X, check, omega, tests))

    X = 21**3
    odd, even = build(X), [Z(5), Z(0, 1)]
    balanced = build(X, balance=True)
    cnt = 0
    for z in disk(X):
        tests = odd if z.norm() % 2 else even
        if all(zero(z, c) is not None for c in tests) != always_zero(z):
            raise AssertionError(('missed test', z))
        if z.norm() % 2 and all(zero(z, c) is not None for c in balanced) != always_zero(z):
            raise AssertionError(('missed balanced test', z))
        if z.norm() <= 256:
            for H in (0, 4, 6, 10):
                all_pass = all(bounded(z, c, H) is not None for c in tests)
                if all_pass != (always_zero(z) or solve(z, Z(0), H) is not None):
                    raise AssertionError(('budget', z, H))
        cnt += 1
    print('D5 slope lists PASS. Checked', cnt, 'constants. Triangle at', X,
          'odd slopes', ' '.join(map(str, odd)))


def number(n):
    # Hexadecimal remains printable for very long CRT outputs.
    return str(n) if n.bit_length() < 2000 else hex(n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('X', nargs='?', type=int)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--balance', action='store_true')
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    if args.X is None or args.X < 1:
        parser.error('supply a positive upper bound on the norm of the target')
    tests = build(args.X, balance=args.balance)
    print('odd list length', len(tests))
    for t in tests:
        print(number(t.x), number(t.y))
    print('even list at all heights')
    print('5 0')
    print('0 1')


if __name__ == '__main__':
    main()
