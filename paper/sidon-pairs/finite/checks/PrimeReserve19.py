"""Reserved 3 with 18 or 19 red targets and an optional mixed row.
All probabilities use rational operations and outward rounding.
Inputs include the independent PASS conditions in PrimeCover19.md.
"""
from fractions import Fraction as F
from Progress20 import step, up, root, P, ceil
from Palette import extend, a_limit

m=4222

def sqrt_hi(x):
    return F(root(up(x)*P),P)

def red(l):
    assert l in (18,19)
    R=F('32.81')/4
    K=(R**2+F(10524,16))/R
    def xx(t):
        return F(t*(t-1),10)
    par=(1,m,F('19.71')*3/8,F('24.51')*3/8,K,R,0,(xx(l)+xx(l-1))/2,
         F(3736)*9/64,F(4089,16))
    cap=xx(l-1)+(l-1)*F('.485')
    # In the mixed case, exclude the two oriented values for t_C - q.
    single=ceil(F(2*P,m)) if l==18 else 0
    w=[F(1)]
    for d in range(l-1):
        if d:
            avg=sqrt_hi((F('.378')+F('.622')/d)*cap)+F('.485')/2
            fee=step(w,d,2000,par,avg)[0]
        else:
            fee=1
        w.append(F(w[-1]*(P-fee-single)//1,P))
        assert w[-1]>0
    return w

def mixed_case(w):
    base=w[-1],w[-2]
    bill=extend((17,0,1),(17,0,0),2,w[-1],base,quad_D=F('10.5'),resolution=64)
    T=F('18.20')
    K=F(10**6,m)
    a=F(a_limit(17,w[-1],w[-2]/w[-1]-1),P)
    v=1/w[-1]-1
    # Two old rows, twelve extra equations per pair.
    scale=F(2,17)*a+F(1,136)*v
    extra=F(12*136,10**6)*(T+sqrt_hi(scale*K*T))
    direct=68+2+51+34+1+34+34+1+1+34
    assert direct==260
    loss=F(bill,10**6*P)+extra+F(direct,m)
    print('mixed charges',up(F(bill,10**6*P)),up(extra),up(F(direct,m)))
    assert loss<1
    return F(w[-1]*(1-loss)*P//1,P)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    plain=red(19)
    print('19 red',int(plain[-1]*P))
    assert plain[-1]>=F(2510295,P)
    tab=red(18)
    print('17 red retaining 18 targets',int(tab[-1]*P))
    full=mixed_case(tab)
    print('18 red and one mixed',int(full*P))
    assert full>=F(8325235,P)
