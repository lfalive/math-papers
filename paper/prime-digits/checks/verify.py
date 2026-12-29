"""Directed integer bounds for the Chen weights. External calculation, no floats.
Use python verify.py. There are no dependencies apart from the Python stdlib."""
from array import array
if not __debug__:
    raise RuntimeError("Run this verification without -O.")
from fractions import Fraction as Q

S = 10**14
M = 500000

def up(n, d):
    return -(-n // d)

def logbounds(x):
    # 2 atanh(r); bound the remaining tail by a geometric sum.
    r = (x - 1) / (x + 1)
    assert 0 < r < 1
    h = 30
    z = sum(2*r**(2*i+1)/(2*i+1) for i in range(h))
    err = 2*r**(2*h+1)/((2*h+1)*(1-r*r))
    return int(z*S), -int(-(z+err)*S//1)

def table():
    # v[j] >= S V(1+j/M), V(u)=u omega(u). Integrate V(t)/t
    # on [j/M,(j+1)/M] with right-end numerator and left denominator.
    v = array('Q',[S])*(M+1)
    for j in range(M,4*M):
        v.append(v[-1]+up(v[j+1-M],j))
    return v

def certify(v,a,b,goal):
    L = 4*logbounds(1/(2*a)-1)[0]
    B = 2*logbounds(b*(1-2*a)/(a*(1-2*b)))[1]
    def top(t):
        return v[up(t.numerator*M,t.denominator)-M]
    C = 4*(top(1/b)-S-logbounds(1/b-1)[0])
    # Uniform mesh with endpoints a and b. Bound by decreasing left sums.
    n = 100000
    den = n*(a.denominator*b.denominator)
    h = int((b-a)*den/n)
    f = int(a*den)
    assert h>0 and f==a*den and f+n*h==b*den and b<Q(1,2)
    D = 0
    for i in range(n):
        x = f+i*h
        j = up((den-x)*M*b.denominator,den*b.numerator)
        D += up(2*(v[j-M]-S)*h*den,x*(den-x))
    print(a,b,'scale',S,'base >=',L,'marked <=',B,'zero <=',C,'single <=',D,
          'margin >=',L-B-C-D,flush=True)
    assert L-B-C-D > goal*S

if __name__ == '__main__':
    v = table()
    certify(v,Q(21,125),Q(117,500),Q(298,100000))
    certify(v,Q(1,6),Q(59,250),Q(8,1000))
    certify(v,Q(27,160),Q(233,1000),Q(1,5000))
