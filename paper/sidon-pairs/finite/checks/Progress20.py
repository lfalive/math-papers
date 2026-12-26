"""Exact rational and integer verification of the conditional recursion, band 20.
Requires the separate row bounds listed in Batch20.md.
"""
from fractions import Fraction as F
from math import comb, isqrt
from heapq import heappush, heappop
P = 10**9
M = 7690
NORM = 10**6
K = F(NORM,M)
E,D,T,R = F('4.68'),F('5.56'),F('9.2'),F('7.50')
X,PI,H = F('52.89'),F('.245'),F(234)
SS = 2*F('10.94')**2
DEFAULT=(20,M,E,D,K,R,PI,X,H,SS)
def ceil(x):
    return -(-x.numerator//x.denominator)
def up(x):
    return ceil(P*x)
def root(x):
    assert x>=0
    return isqrt(x)+1 if x else 0

def a_limit(d,g,r):
    # If a >= u, rescaling to sum of variances u leaves conditional mean >= u.
    def excludes(u):
        q=u/(d*r)
        p=q/(r+q)
        mass=first=second=0
        for i in range(d,-1,-1):
            y=i*(r+q)-d*q
            t=comb(d,i)*p**i*(1-p)**(d-i)
            mass+=t;first+=t*y;second+=t*y*y
            if mass<=g: continue
            z=min(u,y,(first-g*u)/(mass-g))
            if i>0:z=max(z,y-r-q)
            if z<u and second-2*z*first+mass*z*z<g*(u-z)**2:return True
        return False
    lo,hi=0,up(min(d*r,1/g-1))
    while hi-lo>1000:
        mid=(lo+hi)//2
        if excludes(F(mid,P)):hi=mid
        else:lo=mid
    return hi

def step(w,d,eps,parameters=None,mean_cap=None,variance_cap=None,combined_cap=None,ordinary_second=None):
    count,M,E,D,K,R,PI,X,H,SS=parameters or DEFAULT
    # Costs (including probabilities) are rounded UP in units 1/P.
    def div(a,b):return -(-a//b)
    single=div(2*(count-1)*P,M)
    if d==0:return single,0
    n2,n3=comb(d,2),comb(d,3)
    g=w[-1]
    r=w[-2]/g-1
    V=up(1/g-1)
    A=a_limit(d,g,r)
    x=up(X+F(1,4))
    pi,vs=up(PI),up(PI*(1-PI))
    tmax=up(R*w[max(0,d-2)]/g)
    qmax=up(E*w[max(0,d-3)]/g)
    # Floor of the lower bound on the second-order mass at the left endpoint.
    slope=1+1/(d*r)
    z=1+r
    def bmin(a):
        if d==1:return 0
        return max(0,a*slope-P*z)**2*d//(2*(d-1)*P)
    J=up(SS)
    U=up(K*R-R**2 if variance_cap is None else variance_cap)
    assert 0<J<U
    # Affine bounds on the square of the four-row cost. Eliminate c first.
    planes=[]
    if n3:
        for i in range(128):
            y=F(11,10)**i/100000
            t=3*D**2+y*H
            h=t/(n3*y)
            planes.append((ceil(P*P*t/(3+y)+P*h*V),
                           up(3*t/(d*(2+y))-h),up(3*t/(n2*(1+y))-h)))
    if mean_cap is not None:
        # Aggregate two-row mean bounded by mean_cap. Maximize
        # mu + sqrt(s*(X+mu-mu^2)) on [0, min(mean_cap,1/2+sqrt(X+1/4))].
        assert mean_cap>=F(1,2)
        C=up(mean_cap)
        B=up(X+mean_cap-mean_cap**2)
        offset=up((mean_cap-F(1,2))**2)
        radius=P*(X+F(1,4))
    if ordinary_second is not None:
        # A joint second moment of the actual ordinary pair cost, in
        # units M/4. It includes all contributing pair directions.
        assert mean_cap is not None and PI==0 and ordinary_second>0
        moment=up(ordinary_second)
        spread=up(max(0,ordinary_second-mean_cap**2))
    def box(a,b,c,e):
        # a <= P*first <= b, c <= P*second <= e
        s=div(b,d)
        pair=div(d*(8*(pi+root(vs*s))+4*(P//2+root((P+s)*x))),M)
        pair=min(pair,div(d*up((8*PI+4*(F(1,2)+F(root(P*x),P)))*(1+r)),M))
        if mean_cap is not None:
            if B>=0 and (P+s)*offset<=P*radius:
                pair=min(pair,div(d*(8*(pi+root(vs*s))+4*(C+root(s*B))),M))
            pair=min(pair,div(d*up((8*PI+4*mean_cap)*(1+r)),M))
            if combined_cap is not None:
                pair=min(pair,div(d*up(4*combined_cap*(1+r)),M))
        if ordinary_second is not None:
            u=root((P+s)*moment)
            if (P+s)*mean_cap**2<=P*ordinary_second:
                u=min(u,C+root(s*spread))
            pair=min(pair,div(4*d*u,M))
        triple=0
        if n2:
            f,h=2*s,div(e,n2)
            t=(root((f+h)*U) if U*f<=J*(f+h) else root(f*J)+root(h*(U-J)))
            triple=div(48*n2*min(tmax,up(R)+t),NORM)
        quad=0
        if n3:
            q=min(t+i*(b if i>=0 else a)+j*(e if j>=0 else c) for t,i,j in planes)
            quad=div(48*n3*min(qmax,root(q)),NORM)
        return single+pair+triple+quad
    todo=[]
    best=0
    # Popped boxes are split into two covering boxes, or their entire
    # intersection with the feasible region is empty. best and eps only
    # control when to stop. The returned bound is the heap maximum.
    def add(a,b,c,e):
        nonlocal best
        c=max(c,bmin(a))
        e=min(e,V-a)
        b=min(b,V-c)
        if a>b or c>e:return
        val=box(a,b,c,e)
        best=max(best,box(a,a,c,c))
        heappush(todo,(-val,a,b,c,e))
    add(0,A,0,V)
    it=0
    while True:
        neg,a,b,c,e=heappop(todo)
        if -neg<=best+eps:return -neg,it
        if (b-a)*max(1,d//2)>=e-c and b>a:
            u=(a+b)//2
            add(a,u,c,e);add(u,b,c,e)
        else:
            assert c<e
            u=(c+e)//2
            add(a,b,c,u);add(a,b,u,e)
        it+=1
        assert it<100000,(d,b-a,e-c)

def selection(eps=60000,trace=False):
    assert 0<PI<F(1,2) and F('.134')+F('.1035')<=F('.238')
    assert K>2*R and (SS/6)**3>=(K*D*D/16)**2
    assert X>=380*F('.134')+19*F('.1035')
    assert H>=K*(2*E+7*F('.238')*T)/36+3*D*F(root(up(K*T)*P),4*P)
    w=[F(1)]
    for d in range(20):
        cost,it=step(w,d,eps)
        y=w[-1]*(1-F(cost,P))
        w.append(F(y*P//1,P))
        if trace:print(d+1,int(w[-1]*P),cost,it,flush=True)
        assert w[-1]>0,(d,w[-1])
    return w

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    selection(trace=True)
