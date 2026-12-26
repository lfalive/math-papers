"""Rational checks for the secondary matching bound in WoW II 389a."""
from fractions import Fraction as F
from math import comb
from Verify16 import SCALE, K, rows

if not __debug__:
    raise RuntimeError("Run without -O")


def mean(f, n):
    return sum(comb(n,j)*f(j) for j in range(n+1)) / 2**n


# r, pressure coefficient, load allowance, largest edge weight,
# credit per usable neighbour in millionths (d=3,...,10).
DATA = [
    (2, F(93,100), F(897,10000), F(115,1000),
     (10370, 4625, 2000, 750, 310, 139, 59, 24)),
    (1, F(90,100), F(1066,10000), F(104,1000),
     (9359, 4300, 1609, 656, 288, 134, 57, 23))
]


def check():
    I, b = rows("Weights4.txt")
    alpha = 1-F(I,SCALE)
    b[1][-1] = b[1][-2]
    b0, b1 = [[F(x,SCALE) for x in a]+[F(a[-1],SCALE)]*4 for a in b]
    z = lambda j: (b0[j+1]+b1[j])/2
    z2 = lambda j: (b0[j+2]+b1[j])/2
    diff = lambda j: b0[j+1]-b1[j]
    for j in range(K+1):
        assert b0[j] >= b1[j] >= 0
        assert b0[j] >= b0[j+1] and b1[j] >= b1[j+1]
        assert diff(j) >= diff(j+1)
        for f in (z,z2):
            assert f(j)-2*f(j+1)+f(j+2) >= 0
        if j >= 1:
            assert b1[j]-2*b1[j+1]+b1[j+2] >= 0

    C = {d: alpha/2+mean(z,d-1) for d in range(3,12)}
    for r,c,t,cap,wts in DATA:
        assert alpha*c + 2*t + cap <= 1
        prices = []
        for d,w in enumerate(wts,3):
            w = F(w,10**6)
            credit = (d-r)*w
            gain = mean(lambda k: diff(k)-diff(k+1),d-2)/4
            load = mean(lambda k: z(k)-z(k+1),d-2)/2
            own = mean(lambda k: z(k)-b1[k+1],d-1)
            bonus = mean(lambda k: z(k)-2*z(k+1)+z(k+2),d-3)/4
            assert gain > 0 and bonus >= credit
            arc = w/gain
            assert 0 < arc <= min(cap,c*(load-credit)), d
            assert (d-r)*arc <= t+c*(own-credit), d
            print("r,d", r, d, "arc", float(arc), "credit", float(credit))
            prices.append(C[d]-credit)
        assert len(prices) == 8 and min(prices) > 0
        assert all(x>=y for x,y in zip(prices,prices[1:]+[C[11]]))
        base = sum(prices)
        target = F(39916 if r==2 else 39786,10000)
        assert base < target
        assert target + 4*F(max(wts),10**6)*(F(1,5) if r==2 else F(4,7)) < 4
        print("r", r, "base", float(base), "largest fee", max(wts)/10**6)


if __name__ == "__main__":
    check()
    print("All arithmetic checks passed.")
