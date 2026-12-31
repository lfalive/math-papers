"""Exact examples for Sections 1, 3 and 5. Python 3.10+, no dependencies.

The profiles and window enumerations are finite consistency checks. They
do not sample primes or establish the hypotheses on the arithmetic set.
"""
from fractions import Fraction as Q
from random import Random


def block_examples():
    """Check the block calculation by shifting a bit set."""
    for ell in range(1, 11):
        t = 2**ell
        bits = sum(((1 << (t-2**j))-1) << (j*t) for j in range(ell))
        assert bits.bit_count() == (ell-1)*t+1
        for v in range(t+1):
            d = ((bits << v) & ~bits).bit_count()
            assert d == sum(min(v, 2**j) for j in range(ell))
            assert d < t
        if ell >= 5:
            assert 9*(t-1)+2*ell >= 9*t
    print("Block examples", 10)


def select(g, cap, length):
    """Use integer losses scaled by cap squared in Theorem 1."""
    assert cap > 0 and min(g) >= 0 and max(g) <= cap
    mass = sum(g)
    assert 4*mass >= 75*cap*length
    d = [cap*mass-sum(a*b for a, b in zip(g, g[v:])) for v in range(length+1)]
    t = length
    if d[t] < t*cap*cap:
        t = max(range(length+1), key=lambda v: 5*v*cap*cap-2*d[v])
    u = max(range(t+1), key=lambda v: 3*d[t-v]+2*d[v])
    assert 6*d[t]+3*d[t-u]+2*d[u] >= 9*length*cap*cap
    return u, t, d[0]


def round_weights(bits, w):
    """Every weight is in sixths. A move preserves the sum."""
    a = len(w)
    overlaps = [0] + [(bits & (bits >> j)).bit_count() for j in range(1, a)]

    def cost(v):
        return 2*sum(v[i]*v[j]*overlaps[j-i] for j in range(a) for i in range(j))

    assert min(w) >= 0 and max(w) <= 6 and sum(w) % 6 == 0
    price = cost(w)
    while True:
        active = [i for i in range(a) if 0 < w[i] < 6]
        if not active:
            break
        i, j = active[:2]
        x, y = w[:], w[:]
        x[i], x[j] = min(6, w[i]+w[j]), max(0, w[i]+w[j]-6)
        y[i], y[j] = x[j], x[i]
        w = min((x, y), key=cost)
        assert cost(w) <= price
        price = cost(w)
    assert price % 36 == 0
    return [j for j, x in enumerate(w) if x], price // 36


def windows(bits, width, span, cap):
    n = bits.bit_length()
    f = [((bits << (width-1)) >> j & ((1 << width)-1)).bit_count()
         for j in range(n+width)]
    g = [min(x, cap) for x in f]
    mass = width * bits.bit_count()
    assert sum(f) == mass
    length = min(span, 4*sum(g)//(75*cap))
    u, t, loss = select(g, cap, length)
    w = [2*(i < width) + (u <= i < u+width) + 3*(t <= i < t+width)
         for i in range(span+width)]
    shifts, price = round_weights(bits, w)
    assert len(shifts) == width
    assert 18*price+9*cap*cap*length+7*(mass+loss) <= (
        18*cap*mass+18*max(f)*(mass-sum(g)))
    return length != 0


def finite_examples():
    count = active = 0
    for bits in range(256):
        for w in range(1, 5):
            for span in range(5):
                for cap in range(1, w+1):
                    count += 1
                    active += windows(bits, w, span, cap)
    rng = Random(1701)
    for _ in range(500):
        w = rng.randrange(1, 10)
        bits = rng.getrandbits(280)
        count += 1
        active += windows(bits, w, rng.randrange(1, 8), rng.randrange(1, w+1))
    assert active >= 490
    print("Selected pools", count, "with positive span in the bound", active)


def constants():
    c = Q("3.682999")
    other = Q("4.007649")
    e = Q(1, 10**11)
    c0, e0, x0 = Q("3.683007"), Q("4.007653"), Q("0.00000406")
    assert c + 2*400000*e == c0 and other + 400000*e == e0
    b = Q("3.683002247")
    assert c + (other-c)/100000 + 3*e <= b
    assert (e0-c0)*(Q(1, 100000)+Q(1, 399999)) <= x0
    assert c0+e0*x0 < 4 and 1-x0 >= Q(75, 400)*c0
    ratio = Q(1, 100)-Q(1, 400000)-Q(1, 10**12)
    assert ratio*Q("100.026") >= 1 and ratio*10**12 >= 10**9
    for m, target in [(Q("2.733578"), Q("9.999998")), (b, Q("13.496734"))]:
        assert c0*m+e0*x0-c0*c0*ratio/2 < target
    for p, m, target in [(73, Q("2.73357"), 10), (99, b, Q("13.49676"))]:
        q = (2*p+1)**2
        assert ((4*p*p+1+Q(4*p, 10**9))*c0*m/q
                + 2*p*Q("100.026")*m*m/((p+1)*q)+2*e0*x0 <= target)
    assert c*c*199/200 == Q("13.496659225830995")
    assert Q("2.733578") < (10+c*c/200)/c < Q("2.733594")
    print("Rational bounds checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    block_examples()
    finite_examples()
    constants()
