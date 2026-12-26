"""Exact checks for local restrictions on short cycles in quartile 4."""
from fractions import Fraction as F
from VerifySecondary4 import mean, rows, SCALE

if not __debug__:
    raise RuntimeError("Run without -O")

# Pressure, load, largest weight.
P = F(1065,1000)
T = F(31,1000)
MU = F(13,100)
TESTS = (
    ((1,1,2,2), 39993),
    ((1,2,1), 39987),
    ((2,1), 39963),
    ((1,1,1,2,3,3,4,4), 39998),
)


def check():
    I, raw = rows("Weights4.txt")
    alpha = 1-F(I,SCALE)
    assert alpha*P + 2*T + MU <= 1
    b0,b1 = [[F(x,SCALE) for x in row] for row in raw]
    z = lambda j: (b0[j+1]+b1[j])/2
    diff = lambda j: b0[j+1]-b1[j]
    C = {d: alpha/2+mean(z,d-1) for d in range(3,12)}
    credit = {}
    for d in range(3,11):
        G = mean(lambda j: diff(j)-diff(j+1),d-2)/4
        U = mean(lambda j: z(j)-z(j+1),d-2)/2
        B = mean(lambda j: z(j)-b1[j+1],d-1)
        K = mean(lambda j: z(j)-2*z(j+1)+z(j+2),d-3)/4
        assert min(G,U,K) > 0
        for h in range(d):
            a = min(K, h*G*MU, h*G*P*U/(1+h*G*P), G*(T+P*B)/(1+G*P))
            assert 0 <= a <= K
            assert a == 0 if not h else a > 0
            if h:
                arc = a/(h*G)
                assert 0 < arc <= min(MU,P*(U-a))
                assert h*arc <= T+P*(B-a)
                assert credit[d,h-1] <= a
            credit[d,h] = a
    for req, upper in TESTS:
        h = req + (0,)*(8-len(req))
        assert len(h)==8
        prices = [C[d]-credit[d,h[d-3]] for d in range(3,11)]
        assert all(x>=y>0 for x,y in zip(prices,prices[1:]+[C[11]]))
        print("required usable neighbours", h, "coefficient", float(sum(prices)))
        assert sum(prices) < F(upper,10000) < 4
    print("All arithmetic checks passed.")


if __name__ == "__main__":
    check()
