"""Four-cycle bounds by direct averaging on ordered binary choices.

Check the credits for each possible number of usable neighbours,
including an optional cap on the credit per neighbour. Run from
this directory with ordinary Python 3.10 or later.
"""
from fractions import Fraction as F
from itertools import product
from Verify16 import SCALE, rows

if not __debug__:
    raise SystemExit("Run Python without -O so all checks are enabled.")


def average(count, expression):
    values = [expression(sum(bits)) for bits in product(range(2), repeat=count)]
    return sum(values)/len(values)


def costs():
    I, b = rows("Weights4.txt")
    alpha = 1-F(I,SCALE)
    b[1][-1] = b[1][-2]
    y, v = [[F(n,SCALE) for n in line] for line in b]
    z = [(a+b)/2 for a,b in zip(y[1:],v)]
    doubled = [(a+b)/2 for a,b in zip(y[2:],v)]
    for line in (z,doubled,v[1:]):
        assert all(a-b>=b-c>=0 for a,b,c in zip(line,line[1:],line[2:]))
    diff = [a-b for a,b in zip(y[1:],v)]
    assert all(a>=b for a,b in zip(diff,diff[1:]))
    out = {}
    for d in range(3,12):
        # An independent pair of additional trials at a site, then
        # the change if their indicators sum to one.
        C = average(d-1, lambda j:z[j])
        gain = C-average(d-2,lambda j:doubled[j])
        bonus = C-average(d-3,lambda j:z[j+1])
        force = C-average(d-1,lambda j:v[j+1])
        load = C-average(d-2,lambda j:z[j+1])
        assert min(gain,bonus,force,load)>0
        out[d] = (C+alpha/2,gain,bonus,force,load)
    return alpha,out


def pointwise(alpha,values,c,t,mu):
    assert c*alpha+2*t+mu<=1
    table = {}
    for d in range(3,11):
        _,G,K,P,U = values[d]
        line=[]
        for h in range(d):
            w = min(K,h*G*mu,h*G*c*U/(1+h*G*c),G*(t+c*P)/(1+c*G))
            rate = w/(h*G) if h else F()
            assert 0<=rate<=mu and rate<=c*(U-w)
            assert h*rate<=t+c*(P-w) and h*rate*G==w
            line.append(w)
        assert line[0]==0 and line[-1]<=K
        assert all(a<=b for a,b in zip(line,line[1:]))
        assert all(b-a>=c0-b for a,b,c0 in zip(line,line[1:],line[2:]))
        table[d]=line
    return table


def sum_costs(values,discounts):
    prices=[values[d][0]-discounts.get(d,0) for d in range(3,12)]
    assert all(a>=b>0 for a,b in zip(prices,prices[1:]))
    return sum(prices[:-1])


def main():
    alpha,values=costs()
    # Check all 52 choices of (d,h) in each row. Thresholds and
    # weights are rational, with no reliance on printed decimals.
    cases = [
        (2, "0.930", "0.0897", "0.115", "0.010370", "3.9916", "1/5"),
        (1, "0.900", "0.1066", "0.104", "0.009359", "3.9786", "4/7"),
        (2, "0.95824", "0.092079", "0.08896", "0.008052", "3.9932683", "209/1000"),
        (1, "0.855", "0.137216", "0.077", "0.004112", "3.9880746", "29/40"),
    ]
    for r,c,t,mu,rho,bound,threshold in cases:
        a=pointwise(alpha,values,F(c),F(t),F(mu))
        discounts={}
        for d,line in a.items():
            target=d-r
            w=min(line[target],target*F(rho))
            assert all(v>=w-F(rho)*max(0,target-h) for h,v in enumerate(line))
            discounts[d]=w
        base=sum_costs(values,discounts)
        assert base<F(bound) and F(bound)+4*F(rho)*F(threshold)<4
        micro=-((-base*10**9)//1)
        print(f"r={r}, base <= {micro}/10^9, bound {bound}, cycle threshold {threshold}")
    a=pointwise(alpha,values,F("1.065"),F("0.031"),F("0.13"))
    for h,upper in [((1,1,2,2),39993),((1,2,1),39987),((2,1),39963),
                    ((1,1,1,2,3,3,4,4),39998)]:
        price=sum_costs(values,{d:a[d][j] for d,j in enumerate(h,3)})
        assert price<F(upper,10000)
    print("Five parameter rows, 260 pointwise credit checks and four local criteria passed.")


if __name__=="__main__":
    main()
