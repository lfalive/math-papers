"""Small exact checks for the word arguments and exponent choices.

These checks are separate from both the Lean proofs and the analytic proof.
They use only the Python standard library. Run without -O.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd


def arithmetic():
    # Units 1 / 1000 in the scale exponents of Sections 9-12.
    F, H, B, cutoff = 126, 874, 252, 280
    assert 2*cutoff < H-F
    assert cutoff+H-1000-F == 28
    assert 2*F < 253 and F < 127 and 2*(1000-H) == B < 253
    assert 2*H-1000-2*F > 0
    assert 253+254 < 510 and 127+128 == 255
    assert 258+256 > 510 and 258 < 260
    assert 255 < 1000-740
    for s in (Q(74, 100), Q(93, 100)):
        assert 260 - 480*(s-Q(1, 2)) < 980*(1-s)
    assert Q(510, 4)+20 < 430*Q(43, 100)
    assert 170*Q(86, 100) > 130
    assert Q(255, 2)+Q(430, 1000) < 130
    print("Arithmetic exponents verified")


def shift():
    tests = 0
    for bits in range(1, 6):
        F = 1 << bits
        for r in range(1, 20):
            for a in range(1, F*r+1):
                if gcd(a, r) != 1:
                    continue
                s = (F*r)//gcd(a, F*r)
                m = F*s
                g = F*r
                assert m % g == g*g % m == 0
                for c, i, t in ((1, 0, 1), (F-1, -5, 7), (F//2+1, 13, 4)):
                    j = i + r*t*(F*i+c)
                    assert F*j+c == (F*i+c)*(1+g*t)
                    assert (j-i-c*r*t) % s == 0
                    assert gcd(1+g*t, m) == 1
                    tests += 1
    print("Twist congruences", tests)


def bits(x, start, width):
    return (x >> start) & ((1 << width)-1)


def overlap():
    # Full distribution of two opposite windows for small simulated blocks.
    checks = 0
    for n in range(2, 8):
        for h in range(1, n+1):
            for t in range(1 << n):
                for s in range(n-h+1):
                    for u in range(n-h+1):
                        d = max(0, h-abs(s-u))
                        first = max(s, u)
                        hist = Counter((bits(p, s, h), bits(t-p, u, h))
                                       for p in range(1 << n))
                        assert max(hist.values()) <= (1 << (n-2*h+d))
                        if not d:
                            assert len(hist) == (1 << (2*h))
                            assert len(set(hist.values())) == 1
                        else:
                            target = bits(t, first, d)
                            for x, y in hist:
                                val = bits(x, first-s, d)+bits(y, first-u, d)
                                assert (target-val) % (1 << d) in (0, 1)
                        checks += 1
    print("Opposite-window histograms", checks)


def cover():
    # Single-word lower bound on avoidance via the one-step recursion.
    checks = 0
    for n in range(3, 13):
        for h in range(1, n+1):
            for w in range(1 << h):
                # DP state is the trailing h-1 bits.
                mask = (1 << (h-1))-1
                d = Counter(range(mask+1))
                counts = [Q(1)]
                for j in range(1, n-h+2):
                    out = Counter()
                    for v, count in d.items():
                        for b in range(2):
                            z = 2*v+b
                            if z != w:
                                out[z & mask] += count
                    d = out
                    counts.append(Q(sum(d.values()), 1 << (h+j-1)))
                    assert counts[j-1]-counts[j] <= counts[max(0, j-h)]/(1<<h)
                    checks += 1
    print("Avoidance steps", checks)


def transfer():
    # Uniform laws on the 255 nonempty subsets of {0,1}^3.
    checks = 0
    for law in range(256):
        count = law.bit_count()
        if count == 0:
            continue
        weights = [Q((law >> i) & 1, count) for i in range(8)]
        for ps in [(Q(1, 2),)*3, (Q(2, 3), Q(3, 5), Q(1, 4))]:
            for order in range(4):
                error = Q(0)
                for k in range(8):
                    if k.bit_count() > order:
                        continue
                    m = sum(weights[i] for i in range(8) if i & k == k)
                    value = Q(1)
                    for j, p in enumerate(ps):
                        if k & (1 << j):
                            value *= p
                    error = max(error, abs(m-value)/value)
                for a in [1, 2, 3, 17]:
                    z, h, t = Q(1), Q(1), Q(1)
                    for p in ps:
                        z *= 1-p
                        h *= 1+p
                        t *= 1+a*p
                    assert abs(weights[0]-z) <= error*h+t/(a**order)
                    checks += 1
    print("Finite avoidance comparisons", checks)


def intervals():
    # Count de Bruijn strings with fixed starting point.
    for h in range(1, 5):
        m = 1 << h
        count = 0
        for w in range(1 << m):
            v = w + (bits(w, 0, h-1) << m)
            if len({bits(v, j, h) for j in range(m)}) == m:
                count += 1
        assert count == 1 << (m//2)
    # Recover j from prescribed adjacent words in p and N-p.
    cases = 0
    for D in range(1, 7):
        U = 8
        G = U << (2*D)
        for N in (64*G, 65*G-2, 91*G+2, 128*G-4):
            w = N % U
            part = max(range(w+1), range(w+1, U), key=len)
            assert len(part)*2 >= U
            seen = set()
            for j in range(1 << (2*D)):
                key = None
                for u in part:
                    p = 24*G+j*U+u
                    q = N-p
                    current = bits(p, 3, D), bits(q, D+3, D)
                    assert 16*G <= p < 32*G and p+q == N
                    assert key in (None, current)
                    key = current
                assert key not in seen
                seen.add(key)
                cases += 1
            assert len(seen) == 1 << (2*D)
    print("Adjacent-word intervals", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    arithmetic()
    shift()
    overlap()
    cover()
    transfer()
    intervals()
