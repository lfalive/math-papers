"""Directed integer bounds in power-length moving windows. See Sections 7 and 20 of the paper."""
if not __debug__:
    raise RuntimeError("Run this verification without -O.")
from fractions import Fraction as Q
from verify import S, M, table, up, logbounds

def power(v, a, b, delta, goal):
    d = Q(1,2)-delta
    assert 2*a<d<=4*a and a<d-b and a<b and 5*b>1 and a+4*b>1
    assert 4*delta<b and 2*delta<a and b>Q(1,5)
    # Calculate d times the required lower bound. All logs have argument >1.
    lower = 2*logbounds(d/a-1)[0]
    mid = logbounds(b*(d-a)/(a*(d-b)))[1]
    def top(t):
        return v[up(t.numerator*M,t.denominator)-M]
    zero = 2*(top(1/b)-S-logbounds(1/b-1)[0])
    n = 100000
    den = n*(a.denominator*b.denominator)
    h, f = int((b-a)*den/n), int(a*den)
    assert h>0 and f==a*den and f+n*h==b*den and b<Q(1,2)
    single = 0
    for i in range(n):
        x = f+i*h
        j = up((den-x)*M*b.denominator,den*b.numerator)
        single += up((v[j-M]-S)*h*den,x*(den-x))
    margin = ((lower-mid-zero-single)*d.denominator)//d.numerator
    print('a,b,d',a,b,d,'scaled',lower,mid,zero,single,'margin >=',margin,'/',S)
    assert margin > goal*S

if __name__ == '__main__':
    v = table()
    power(v,Q(1,8),Q(269,1000),Q(15,1000),Q(1,100))
    power(v,Q(3,20),Q(1,4),Q(5,1000),Q(12,1000))
    power(v,Q(4,25),Q(121,500),Q(25,10000),Q(1,1000))
    power(v,Q(1,6),Q(59,250),Q(5,10000),Q(12,10000))
    power(v,Q(21,125),Q(117,500),Q(2,10000),Q(25,100000))
    power(v,Q(27,160),Q(233,1000),Q(1,100000),Q(6,100000))
