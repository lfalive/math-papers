"""Rational inequalities for q=4. See Section 11. No optimizer needed."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,product
if not __debug__: raise ValueError('Assertions required')
S=15120
M=49376
keys=(-5,-4,-3,-2,2,3,4,5,6,7,8,9,10)
prices={
    2:(51766,846,0,0,63145,0,19785,42584,50838,58398,65958,70705,70705),
    3:(27574,0,0,0,0,25174,9705,27464,30678,33198,35718,35425,30385),
    4:(18939,0,0,0,0,0,4665,19904,20598,20598,20598,17785,10225)
}
f=[0,0,0,-76914,-37032,12344,20598,28158,35718,40465,40465]
def price(l,x):return prices[l][keys.index(x)]
def types(t):
    for i in range(t+1):
        for j in range(t-i+1):
            for k in range(t-i-j+1):
                yield i,j,k

@lru_cache(None)
def prior(j,k):
    return sum(F(comb(k,h)*3**(k-h)*(-2)**h,2*j+2*k+h+1) for h in range(k+1))

def gain(t,items):
    slots=t-2
    def cap(x):
        if x>0:return x-2
        if x==-5:return 8
        return max(0,-x-3)
    base=0
    for initial in combinations(range(t),slots):
        options=[cap(x) for i,x in enumerate(items) if i in initial or x>0]
        base+=sum(sorted(options,reverse=True)[:slots])-sum(cap(items[i]) for i in initial)
    val=F(base,comb(t,slots))
    h=items.count(-5)
    best=max([0]+[cap(x) for x in items if x>0])
    if t==3:val+=F(h*best,30)*(2 if h==1 and sum(x>0 for x in items)==2 else 1)
    if t==4 and h>=2:
        better=all(x>0 or x==-5 for x in items)
        val+=h*(h-1)*best*(F(13,420) if better else F(1,60))
    singles=sorted([cap(x) for x in items if x>0],reverse=True)
    if t==4 and len(singles)>=2 and h:
        val+=h*(4-h)*singles[1]*F(1,45)
    return val

@lru_cache(None)
def tax(t,i,j,k):
    if t>=5:return 2*S
    ans=None
    for a,b,c in product(range(i+1),range(j+1),range(k+1)):
        low=(2,)*a+(-2,)*(i-a)+(3,)*b+(-3,)*(j-b)+(4,)*c+(-4,)*(k-c)
        for high in combinations_with_replacement((-5,5,6,7,8,9,10),t-i-j-k):
            items=low+high
            cost=sum(price(t,x) for x in items)-S*gain(t,items)
            if ans is None or cost>ans:ans=cost
    return ans

def check():
    # Integrals of x^a (1-x)^b appearing in the recovery estimates.
    def moment(a,b):return F(1,(a+b+1)*comb(a+b,a))
    assert moment(2,2)==F(1,30) and moment(2,3)==F(1,60)
    assert 3*moment(2,3)-2*moment(2,4)==F(13,420)<F(1,30)
    assert moment(2,3)+moment(3,2)/3==F(1,45)
    assert 3*moment(2,2)-2*moment(2,3)==F(1,15)
    assert min(sum(prices.values(),()))>=0
    assert f[3:]==sorted(f[3:])
    count=0
    for t in range(2,11):
        for i,j,k in types(t):
            l=i+j+k
            key=t if l==1 else -min(t,5)
            income=0 if i else S*max(0,t-l-1)*prior(j,k)
            score=income+i*price(2,key)+j*price(3,key)+k*price(4,key)-tax(t,i,j,k)
            for d in range(max(3,t),min(2*t,11)):
                assert score+M*(d-t)>=f[d],(t,i,j,k,d,score)
                count+=1
    # t>10 and >10 low neighbors
    assert 11*min(price(l,-5) for l in (2,3,4))-2*S>=f[10]
    ratio=F(sum(f[3:]),2*M)
    assert ratio==F(31901,49376)>F(16,25)
    print('q=4 verified',count,'inequalities. Deletion threshold',ratio,'times m, above 16/25.')
if __name__=='__main__':check()
