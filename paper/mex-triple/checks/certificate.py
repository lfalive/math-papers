"""Fixed-point certificate for a Mellin coefficient of the Kimberling partition.
Only integer arithmetic is used.  No external packages or data are needed.
All complex pairs represent their value divided by Q.  See the proof for bounds.
"""
Q = 10**40
N = 960000


def logarithm(a, b):
    assert b <= a <= 3*b
    z = Q*(a-b)//(a+b)
    zz = z*z//Q
    t = z
    v = 0
    for k in range(1, 132, 2):
        v += t//k
        t = t*zz//Q
    return 2*v


def weight(u, v, a, b):
    # exp(-(u+iv) log(a/b)), rescaled by Q
    h = logarithm(a, b)
    x, y = (-u*h)//(8192*Q), (-v*h)//(8192*Q)
    p, q = Q, 0
    for j in range(32, 0, -1):
        p, q = Q+(x*p-y*q)//(Q*j), (x*q+y*p)//(Q*j)
    for _ in range(13):
        p, q = (p*p-q*q)//Q, (2*p*q)//Q
    return p, q

# z0 has 22 places after the decimal point in each component.
U = 7878827906659335216432 * 10**18
V = 16271149373655103638411019 * 10**18


def certify_root():
    h2, h3 = logarithm(2, 1), logarithm(3, 1)
    x, y = weight(U, V, 2, 1)
    a, b = weight(U, V, 3, 1)
    assert abs(Q+x+a)+abs(y+b) < 10**19
    assert -(x*h2+a*h3)*5 > 4*Q*Q
    print("root residual numerators", Q+x+a, y+b)


def certify_upper_exponent():
    for u, sign in ((78788491, 1), (78788492, -1)):
        residual = sum(weight(u * 10**32, 0, d, 1)[0] for d in (2, 3)) - Q
        assert sign * residual > Q // 10**10
        print("upper exponent bracket numerator", u, residual)


def discrepancy(n):
    # Generate 3 F(0),...,3 F(n-1) directly from the original greedy rules.
    used = bytearray(n)
    is_b = bytearray(n)
    used[1:4] = b'\x01\x01\x01'
    v = 2
    is_b[v] = 1
    while True:
        u = 2*v
        while u < n and used[u]:
            u += 1
        if u < n:
            used[u] = 1
        v += 1
        while v < n and used[v]:
            v += 1
        if v == n:
            break
        used[v] = is_b[v] = 1
        if u+v < n:
            assert not used[u+v]
            used[u+v] = 1
    count = 0
    out = []
    for k in range(n):
        count += is_b[k]
        out.append(33*count-18*k+13)
    return out


def certify_integral():
    assert N % 6 == 0
    f = discrepancy(N)
    assert max(map(abs, f)) < N
    x, y = 0, 0
    for d in (2, 3):
        a, b = Q, 0
        for k in range(N//d, N):
            c, e = weight(U, V, d*(k+1), N)
            x += f[k]*(a-c)
            y += f[k]*(b-e)
            a, b = c, e
        print("cumulative integer pair at", d, x, y)
    assert x*x+y*y > (3*Q*25000)**2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not run with assertions disabled")
    certify_upper_exponent()
    certify_root()
    certify_integral()
