"""Exact examples over Q(sqrt(2),sqrt(3)) for Sections 5-7.

A vector (a,b,c,d) means a+b*sqrt(2)+c*sqrt(3)+d*sqrt(6).
The four basis elements are linearly independent over the rationals.
"""
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run Python without -O to check every claim.")


def value(a,b=0,c=0,d=0):
    return tuple(map(F,(a,b,c,d)))


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def mult(x,y):
    # The two low bits of the index encode the two square roots.
    out=[F() for _ in range(4)]
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            out[i^j]+=a*b*(2 if i&j&1 else 1)*(3 if i&j&2 else 1)
    return tuple(out)


def test(image,rate,coincidence):
    points=set(image)
    seen={}
    for x,u in points:
        seen.setdefault(plus(x,mult(rate,u)),set()).add((x,u))
    assert len(seen)==len(points)-1
    assert [s for s in seen.values() if len(s)>1]==[coincidence]
    print(len(points),"points give",len(seen),"values with one collision.")


def sign(x):
    # The arguments of sign() lie in Q(sqrt(2)).
    a,b,c,d=x
    assert c==d==0
    if not b or a*b>=0:
        return int(a+b>0)-int(a+b<0)
    return (1 if a>0 else -1)*(1 if a*a>2*b*b else -1)


def compare(x,y):
    return sign(plus(x,mult(value(-1),y)))


def least_gaps(k,embedding):
    def rank(x,y):
        g=plus(x,mult(value(-1),y))
        a,b,c,d=g
        assert c==d==0
        h=value(a,embedding*b)
        return mult(h,h),mult(g,g)

    best=None
    pairs=[]
    for x,y in combinations(k,2):
        new=rank(x,y)
        order=-1 if best is None else (compare(new[0],best[0]) or compare(new[1],best[1]))
        if order<0:
            best=new
            pairs=[]
        if order<=0:
            pairs.append({x,y})
    return pairs


def main():
    zero,one,two,three=map(value,range(4))
    a,b=value(0,1),value(0,0,1)
    rows={(zero,zero),(one,zero),(zero,a),(two,one),(three,one),(three,two)}
    test(rows,value(0,F(1,2)),{(zero,a),(one,zero)})
    A={zero,one,two,three,a,b}
    K=(zero,one,two,value(6,1))
    # Four nonparallel triples parametrized by heights 0, 1, 2.
    P=set(product(A,A))
    for x,y in product(K[:3],repeat=2):
        assert (x,y) in P
    assert K[:3]==(zero,one,two)
    rate=value(0,0,F(6,34),F(-1,34))
    assert mult(K[-1],rate)==b
    test(product(A,K),rate,{(zero,K[-1]),(b,zero)})
    for embedding in (1,-1):
        assert least_gaps(K,embedding)==[{zero,one},{one,two}]
    K=(zero,one,two,value(4,1))
    assert least_gaps(K,1)==[{zero,one},{one,two}]
    assert least_gaps(K,-1)==[{two,K[-1]}]
    assert len(least_gaps((zero,one,two,three),1))==3
    print("All five gap multiplicities verified over the quadratic field.")


if __name__=="__main__":
    main()
