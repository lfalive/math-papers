"""Directed bounds for the number of realizable rough Gaussian P7 values.

Scale X is the norm of the second value. Only the numerical inequalities of
the sieve argument are certified here. No use of floating point arithmetic.
"""
from math import isqrt, prod

K = 100_000
S = 10**14
D = 1800     # lower bound on prime exponents, divided by K
B = 8300     # linear sieve level
T = 93600    # starting cutoff for simultaneous inert primes
A = 84000    # total exponent for five marked divisors
R = 99990    # initial half-dimensional sieve level


def up(n, d):
    if n < 0 or d <= 0:
        raise ArithmeticError((n, d))
    return (n+d-1)//d


def functions(upper):
    """f_*, F_* in units 1/S, with t=i/D."""
    f = [0]*(B+1)
    F = [2*S]*(B+1)
    divide = up if upper else int.__floordiv__
    for i in range(2*D, B):
        j = i-D
        f[i+1] = f[i]+divide(F[j+int(upper)], j+int(not upper))
        F[i+1] = F[i]+divide(f[j+int(upper)], j+int(not upper))
    return f, F


def first_term():
    f, _ = functions(False)
    _, F = functions(True)
    lower = D*f[B]//B
    upper = up(D*F[B], B)
    # atanh sqrt(1-t/r) from below, keeping three positive terms
    v = isqrt(S*S*(R-T)//R)
    h = v + v**3//(3*S**2) + v**5//(5*S**4)
    num = lower-up((S-h)*upper, S)
    if num <= 0:
        raise ArithmeticError('nonpositive contribution')
    # r < 1, so we can discard the factor 1/sqrt(r) for this lower bound.
    return num


def retained(m):
    """Lower bound 1 - integral_(2d/H)^1 (1-v)^(3/2) dv/v, H=m/(12*K)."""
    z = up((m-24*D)*S, m)
    if not 0 <= z < S:
        raise ArithmeticError('bad sieve ratio')
    # Integral = 2 sqrt(z) sum_{j>=0} z^(j+2)/(2j+5).
    p = up(z*z, S)
    acc = 0
    for j in range(24):
        acc += up(p, 2*j+5)
        p = up(p*z, S)
    acc += up(p*S, 53*(S-z))
    return S-up(2*(isqrt(z*S)+1)*acc, S)


def large_inert():
    cost = 0
    # 3*pi/(2*sqrt(2)) < 3*(22/7)/(2*sqrt(2))
    c = up(33*S*S, 7*isqrt(2*S*S))
    for i in range(T, K):
        m = 12*B+7*(K-i)
        P = retained(m)
        lo = m-7
        root = isqrt(lo*S*S//(12*K))
        # integrate c*d/(2u H^(3/2) P(H)); H decreases as u increases.
        cost += up(c*D*12*S*S, 2*i*lo*root*P)
    return cost


def five_marks():
    # H_j(v) = integral_{u_i>=d, sum u_i<=v} prod du_i/u_i.
    # v H_j'(v) = j H_(j-1)(v-d).
    H = [S]*(A+1)
    for j in range(1, 5):
        G = [0]*(A+1)
        for i in range(j*D, A):
            G[i+1] = G[i]+up(j*H[i+1-D], i)
        H = G
    val = 0
    for i in range(5*D, A):
        root = isqrt((K-4*D-i-1)*S*S//K)
        val += up(5*H[i+1-D]*(A-i)*S, i*A*root)
    _, F = functions(True)
    return up(val*F[4*D]*8*A, 4*S*prod(range(4, 9))*(8*A-5*K))


if __name__ == '__main__':
    if not (5*D < A < K-4*D and T < R < K and 12*B < K):
        raise ArithmeticError('sieve parameters')
    start, lost, marks = first_term(), large_inert(), five_marks()
    print('Gaussian P7 mesh', K, 'scale', S)
    print('base >=', start, 'large inert <=', lost, 'five marks <=', marks)
    print('P7 margin >=', start-lost-marks, '/', S)
    if 125*(start-lost-marks) <= S:
        raise ArithmeticError('insufficient margin')
