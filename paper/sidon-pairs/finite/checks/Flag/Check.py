"""Exact finite-dimensional certificate for eighteen same-residue rows.
Only the standard library is needed for verification. See README.md for the
argument linking the row moments to these scalar and Gram constraints.
"""
from fractions import Fraction as Q
from math import comb as C, isqrt
from pathlib import Path

N = 18
M = 4222
ALPHA = Q(4188, M)
SCALE = (0, 5, 35, 15)
UNIT = (0, Q(4, M), Q(48, 10**6), Q(48, 10**6))
# RankMeans19.py, 18 rows, top 1 through 17 neighbours, thousandths
HH = (0, 2734, 2708, 2694, 2681, 2669, 2662, 2656, 2652,
      2648, 2645, 2642, 2638, 2635, 2633, 2631, 2629, 2626)


def root(t, p=10**6):
    a = Q(isqrt(t*p**2 // 1) + 1, p)
    assert a*a >= t
    return a


def gram(d):
    if d <= 0:
        return Q(0)
    gamma, beta = Q('.378'), Q('.485')
    amp = (gamma + (1-gamma)/d) * (17*beta + 17*16*Q('.09') + Q('.0065'))
    return (root(amp) + beta/2 + 2*Q('.0284')) / ALPHA**2


def mean_cap(h):
    a = gram(17)
    if h <= 1:
        return a
    l = N-h
    pairs = (h*(h-1)*Q(HH[h-1], 1000)/ALPHA**2 +
             2*h*l*gram(h) + l*(l-1)*gram(l-1))
    return min(a, pairs/(N*17))


def row_arithmetic():
    k, g, t = Q(10**6, M), Q('44.151'), Q('18.20')
    p, q = Q('69.12'), Q('12.65')
    b = ALPHA
    assert gram(17)*b**2 < 4
    x = 17**2*Q('.090') + Q('.0065')
    assert (root(x+4) + 2*root(Q('.0284')))**2 <= 37*b**3
    assert q <= 13*b**3 and k*p*q <= 475**2*b**10
    assert (2480*b**4 - k*q/4 - k*t/24)**3 >= Q(3, 4)**3*(k*g)**2*p
    assert Q('9.401') <= Q('9.72')*b**4
    assert (2*k*Q('9.401') + 7*g*t)/36 + 3*root(Q('127.04')*k*t)/4 <= 870*b**5
    for raw, off, cap in [('95.51', '87.24', 96), ('127.04', '117.29', 128)]:
        assert (8*Q(raw)+28*(Q(off)+k*g*(k+g)/10**6)) <= 36*cap*b**6


class Linear(dict):
    """Sparse affine functional. Index -1 denotes the constant term."""
    def __init__(self, arg=0):
        super().__init__(arg if isinstance(arg, dict) else {-1: Q(arg)})

    def __add__(self, y):
        out = Linear(self)
        for i, v in Linear(y).items():
            out[i] = out.get(i, 0) + v
        return out

    def __mul__(self, x):
        return Linear({i: x*v for i,v in self.items()})

    def __neg__(self):
        return self*(-1)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __truediv__(self, d):
        return self * (1/Q(d))

    __rmul__ = __mul__
    __radd__ = __add__


class Program:
    def __init__(self):
        self.size = 0
        self.equalities, self.inequalities, self.blocks = [], [], []

    def var(self, n=None, positive=False):
        if n is not None:
            return [self.var(positive=positive) for _ in range(n)]
        x = Linear({self.size: Q(1)})
        self.size += 1
        if positive:
            self.ge(x)
        return x

    def eq(self, *rows):
        self.equalities.extend(map(Linear, rows))

    def ge(self, *rows):
        self.inequalities.extend(map(Linear, rows))

    def psd(self, rows):
        for j, row in enumerate(rows):
            assert len(row) == len(rows)
            assert all(row[k] == rows[k][j] for k in range(j))
        self.blocks.append(rows)


def system(h):
    """All inequalities are written as nonnegative affine functionals."""
    assert 0 <= h <= N
    s = Program()
    g = s.var(N+1, True)
    x = {d: s.var(5, True) for d in range(1, N)}
    mean = s.var(3)
    s.eq(g[0]-1, g[1]-1)
    # Index r is one less than the number of rows in a bad event.
    v, a, b = {}, {}, {}
    for r in range(1, 4):
        for e in range(r+1, N+1):
            v[r,e] = s.var(r+1, True)
            if e < N:
                a[r,e] = s.var(r+1)
            b[r,e-1] = s.var(r+1)
        z = [y*SCALE[r]**2 for y in v[r,r+1]]
        mu = mean[r-1]
        if r == 1:
            s.ge(37-z[0]-z[1], mean_cap(h)-mu, gram(1)*mu-z[0])
        if r == 2:
            s.ge(475-z[0]-z[1], 2480-z[0]-2*z[1]-z[2], 13*mu-z[0], 13-mu)
        if r == 3:
            s.ge(96+Q(32*h, N)-z[0]-2*z[1]-z[2],
                 870-z[0]-3*z[1]-3*z[2]-z[3],
                 Q('9.72')*mu-z[0], Q('9.72')-mu)
    for d in range(1, N):
        s.eq(sum(x[d])-g[d], *x[d][d+1:])
        s.psd([[x[d][0], g[d]], [g[d], 1]])
        if d+1 < N:
            # Each y is the squared mass of the next good indicator after
            # averaging out the newly added coordinate. Level 4 means >=4.
            y = [x[d+1][j]*Q(d+1-j, d+1) for j in range(4)]
            y.append(s.var(positive=True))
            s.ge(max(Q(0), Q(d-3, d+1))*x[d+1][4]-y[4])
            u = s.var(5)
            s.eq(sum(u)-g[d+1])
            s.ge(u[0]-x[d+1][0], x[d][0]-u[0],
                 (d+1)*(u[0]-x[d+1][0])-x[d+1][1])
            s.psd([[x[d][0], u[0], g[d]], [u[0], y[0], g[d+1]],
                   [g[d], g[d+1], 1]])
            for j in range(5):
                s.psd([[x[d][j], u[j]], [u[j], y[j]]])

        cost = cost2 = 0
        for r in range(1, min(d, 3)+1):
            scale = SCALE[r]
            unit = UNIT[r]*scale
            mu = mean[r-1]/scale
            maxmu = [0, gram(d), Q(13), Q('9.72')][r]/scale
            new = b[r,d]
            for j in range(r+1):
                # Gram matrix of old success, next support average,
                # the difference of consecutive support averages, next
                # success averaged over the new row, and (for j=0) one.
                count = C(d, j)
                fac = isqrt(count)
                factor = Q(fac**2, count)
                lam = Q(r+1-j, d+1-j)
                old = a[r,d][j] if d>r else 0
                cross = ((1-lam)*old + lam*new[j])*fac
                t = v[r,d+1][j]
                W = [[x[d][j]*factor, cross], [cross, t]]
                if d>r:
                    diff = v[r,d][j] - t
                    s.ge(diff, v[r,r+1][j] - t - ((1-lam)/lam)**2*diff)
                    c = lam*(old-new[j])*fac
                    W[0].append(c)
                    W[1].append(0)
                    W.append([c, 0, diff])
                if d+1 < N:
                    row = [u[j]*factor, a[r,d+1][j]*fac] + [0]*(d>r)
                    for col, val in zip(W, row):
                        col.append(val)
                    W.append(row+[y[j]*factor])
                if j == 0:
                    row = [g[d], mu] + [0]*(d>r) + [g[d+1]]*(d+1<N)
                    for col, val in zip(W, row):
                        col.append(val)
                    W.append(row+[1])
                s.psd(W)
            if d+1 < N:
                old = a[r,d+1]
                s.ge(maxmu*(g[d]-g[d+1])-new[0]+old[0], old[0])
                cost2 += unit*C(d,r)*sum(C(r,j)*(new[j]-old[j]) for j in range(r+1))
                corr = sum(old[j]*C(r+1,j) for j in range(r+1))
                s.psd([[x[d+1][r+1], corr], [corr, mu/(unit*C(d+1,r+1))]])
            s.ge(maxmu*g[d]-new[0])
            cost += unit*C(d,r)*sum(C(r,j)*new[j] for j in range(r+1))
        s.ge(g[d]-g[d+1], cost-g[d]+g[d+1])
        if d+1 < N:
            s.ge(cost2-g[d]+2*g[d+1]-sum(y))
    s.target = g[N]
    return s


def positive_semidefinite(W):
    """Exact Schur complement test on an integer symmetric matrix."""
    while W:
        p = W[0][0]
        assert p >= 0
        if p == 0:
            assert not any(W[0])
            W = [row[1:] for row in W[1:]]
        else:
            W = [[p*W[i][j]-W[i][0]*W[j][0] for j in range(1,len(W))]
                 for i in range(1,len(W))]


def check(s, cert):
    # The multipliers are stored as one common denominator followed by
    # the equality, nonnegative, and symmetric-block entries in that order.
    it = iter(cert)
    den = next(it)
    assert den > 0
    residual = den*s.target
    for row in s.equalities:
        residual -= next(it)*row
    for row in s.inequalities:
        p = next(it)
        assert p >= 0
        residual -= p*row
    for rows in s.blocks:
        n = len(rows)
        W = [[0]*n for _ in range(n)]
        for j in range(n):
            for i in range(j+1):
                z = next(it)
                W[i][j] = W[j][i] = z
                residual -= (2 if i<j else 1)*z*Linear(rows[i][j])
        positive_semidefinite(W)
    assert next(it, None) is None
    # All primal variables in the probabilistic construction have modulus
    # <= 20. No exact stationarity of the rounded dual is needed.
    val = residual.pop(-1, 0)
    assert all(0 <= i < s.size for i in residual)
    err = 20*sum(abs(v) for v in residual.values())
    return (val-err)/den


def verify():
    row_arithmetic()
    cert = list(map(int, Path(__file__).with_name('dual.txt').read_text('ascii').split()))
    results = []
    for h in range(19):
        s = system(h)
        lower = check(s, cert)
        print(h, int(lower*10**9))
        assert lower >= Q(1, 1000)
        results.append(lower)
    print('PASS', s.size, len(s.blocks), len(cert)-1, min(results)*10**9//1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
