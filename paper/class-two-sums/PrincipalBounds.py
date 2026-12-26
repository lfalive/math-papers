"""Integer certificate for eliminating small principal factors on the odd side.

The argument uses d=9/80, b=1/4, t=1/5, theta=4999/10000.
All integrals are in units H_{z,J}/theta as in the manuscript.
No floating point is used. This checks the constants, not the analytic estimates.
"""
K = 100_000
S = 10**14
D, B, T, A = 9*K//80, K//4, K//5, 4999*K//10000


def up(num, den):
    if num < 0 or den <= 0:
        raise ValueError("bad bound")
    return (num + den - 1)//den


def sieve(upper):
    f = [0]*(A+1)
    F = [2*S]*(A+1)
    divide = up if upper else int.__floordiv__
    for i in range(2*D, A):
        a = i-D+int(upper)
        b = i-D+int(not upper)
        f[i+1] = f[i]+divide(F[a], b)
        F[i+1] = F[i]+divide(f[a], b)
    return f, F


def log_upper(start):
    # Upper enclosure of S*log(i/start), including negative values.
    table = [0]*(K+1)
    for i in range(start, K):
        table[i+1] = table[i]+up(S, i)
    for i in range(start, 1, -1):
        table[i-1] = table[i]-S//i
    return table


def forward():
    lower, _ = sieve(False)
    _, upper = sieve(True)
    # First cost subtracts half of each mark in (d,b]. The second
    # subtracts one half for each isolated principal mark in (d,t].
    # For the latter, sift the remaining cofactor to x^(1/6).
    all_cost = isolated = 0
    for i in range(D, B):
        all_cost += up(A*upper[A-i], 2*i*(A-i-1))
        if i < T:
            isolated += up(A*S, 2*i*(A-i-1))
    return lower[A], all_cost, isolated


def reverse():
    h = log_upper(B)
    all_three = sum(up(2*K*h[i+1-B],3*i*(K-i-1)) for i in range(2*B,K-B))
    # One marked factor. With probability 1/2 it is nonprincipal
    # (lower endpoint d), otherwise it must exceed t.
    def singles(q):
        g = log_upper(q)
        three = four = 0
        for i in range(2*B, K-q):
            den = i*(K-i-1)
            v = h[i+1-B]
            if i >= K-B:
                three += up(K*v, den)
            if i < K-B-q:
                # 1-i/K <= 2b. The paired integral has a sum of logs.
                extra = g[K-i-q]+h[K-i-B]
                four += up(K*v*extra, 3*den*S)
        return three, four
    return all_three, *singles(D), *singles(T)


def verify():
    if not (4*B == K and 6*D < K < 6*B and
            D < T < B and A-B>D and K < 6*(A-T) < 6*(A-D) < 3*K):
        raise ArithmeticError("invalid cutoffs")
    base, cost, extra = forward()
    triple, m3, m4, n3, n4 = reverse()
    margin = base-cost-extra-triple-up(m3+m4+n3+n4,2)
    print("D5 principal-pair obstruction: mesh", K, "scale", S)
    print("base lower, marks and isolated upper",base,cost,extra)
    print("triple upper, then one mark 3/4 for d and t",triple,m3,m4,n3,n4)
    print("margin >=",margin,"/",S)
    if 1000*margin <= S:
        raise ArithmeticError("margin too small")


if __name__ == "__main__":
    verify()
