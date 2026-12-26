"""Directed integer enclosures for the two-sided odd-target sieve.

No floating point. All table entries are integers in units 1/S.
K is the denominator for exponent mesh points. This script proves
the numerical inequality only. The analytic inputs are in the paper.
"""
from fractions import Fraction as Q
from math import factorial

K=100000
S=10**14
d=14*K//100
b=42*K//100
a=666*K//1000
c=a-2*d

def div(n,r,up):
    if n<0 or r<=0:
        raise ValueError('Expected a nonnegative numerator and positive denominator')
    return (n+r-1)//r if up else n//r

def tables(up):
    # h(t)=log((t-d)/d) from 2d; f,F evaluated at t/d.
    h=[0]*(K+1)
    f=[0]*(K+1)
    F=[2*S]*(K+1)
    for i in range(2*d,K):
        j=i+int(up)-d
        den=i+1-int(up)-d
        h[i+1]=h[i]+div(S,den,up)
        f[i+1]=f[i]+div(F[j],den,up)
        F[i+1]=F[i]+div(f[j],den,up)
    return h,f,F

lo,little,_=tables(False)
hi,_,big=tables(True)

def forward():
    base=div(K*little[a],a,False)
    single=pp=nn=0
    for i in range(d,b):
        single+=div(K*big[a-i],2*i*(a-i-1),True)
        if i>=2*d:
            nn+=div(K*hi[i+1]*big[a-i],12*i*(a-i-1)*S,True)
            if i<c:
                pp+=div(K*lo[i]*little[a-i-1],8*(i+1)*(a-i)*S,False)
    return base,single,pp,nn

def reverse():
    # Upper bound the base masses, lower bound the subtractions.
    pp=pnn=nnnn=credit=0
    for i in range(b,K//2):
        pp+=div(K*S,2*i*(K-i-1),True)
    for i in range(2*d,K-2*d):
        denom=i*(K-i-1)
        if i<K-b:
            pnn+=div(K*hi[i+1],4*denom,True)
        nnnn+=div(K*hi[i+1]*hi[K-i],48*denom*S,True)
        if i<b:
            den=(i+1)*(K-i)
            credit+=div(K*lo[i],12*den,False)
            credit+=div(K*lo[i]*lo[K-i-1],24*den*S,False)
    return pp,pnn,nnnn,credit

def verify():
    base,single,pp,nn=forward()
    two,three,four,credit=reverse()
    five=Q((K-b-4*d)**4*K,24*24*16*d**4*b)
    high=Q(9,2)*sum(Q((K-j*d)**(j-1)*K,factorial(j)*factorial(j-1)*d**j)
                    for j in [6,7])
    left=Q(base-single+pp-nn,S)
    right=Q(2*K,a)*(Q(two+three+four-credit,S)+five+high)
    print('scale',S,'mesh',K)
    print('forward +base -P +PP -NN',base,single,pp,nn)
    print('reverse +PP +PNN +NNNN -credit',two,three,four,credit)
    print('forward lower',int(left*S),'reverse upper',-((-right*S)//1))
    print('margin floor',((left-right)*S)//1)
    if left-right<=Q(3,1000):
        raise ArithmeticError('Enclosures insufficient')
    print('margin > 3/1000')

if __name__=='__main__':
    verify()

def chen():
    # Weight 1 - (# marked)/2, d=0.168 > 1/6, b=0.234.
    # Prices below are normalized by H_z/theta.
    x,y,t=168*K//1000,234*K//1000,4999*K//10000
    assert x+4*y>K and t<3*x and 2*x<t and t-y>x
    # log((t-x)*(t-y)/(x*y)) from integrals of the reciprocal.
    def lowlog(n,m):
        return sum(S//(i+1) for i in range(m,n))
    fwd=lowlog(t-x,x)+lowlog(t-y,y)
    # h_z(s) = log((s-z)/z) in integer mesh coordinates.
    def logarithms(z,up):
        v=[0]*(K+1)
        for i in range(z+1,K+1):
            v[i]=v[i-1]+div(S,i-int(up),up)
        for i in range(z-1,0,-1):
            v[i]=v[i+1]-div(S,i+int(up),not up)
        return v
    low=logarithms(y,False)
    high=logarithms(y,True)
    other=logarithms(x,True)
    all3=one3=all4=one4=0
    for i in range(2*y,K-x):
        den=i*(K-i-1)
        h=high[i+1-y]
        if i<K-y:
            all3+=div(2*K*h,3*den,True)
        else:
            one3+=div(K*h,den,True)
        if i<K-2*y:
            all4+=div(K*h*high[K-i-y],3*den*S,True)
        if i<K-y-x:
            if i<K-2*y:
                extra=other[K-i-x]-low[K-i-1-y]
            else:
                extra=other[K-i-x]+high[K-i-y]
            one4+=div(K*h*extra,3*den*S,True)
    gap=fwd-all3-one3-all4-one4
    print('Chen +forward -all3 -one3 -all4 -one4',fwd,all3,one3,all4,one4)
    print('Chen lower gap',gap,'scale',S)
    if gap*2000<=S:
        raise ArithmeticError('Chen margin not certified')
    print('Chen margin > 1/2000')

if __name__=='__main__':
    chen()
