"""Exact fixed-prime decision for traceless Gaussian splittings (standard library).

Inputs are integer pairs in R=Z[i]. The two primes refer to Q = -det.
An upper bound on a unit search is *not* a bound on solutions. No negative
answer is returned without a checked unit and complete orbit reduction.
"""
import argparse
from dataclasses import dataclass
from math import isqrt

@dataclass(frozen=True, slots=True)
class G:
    x: int
    y: int = 0

    def __add__(self, other):
        if type(other) is int:
            return G(self.x + other, self.y)
        return G(self.x + other.x, self.y + other.y)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.x, -self.y)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if type(other) is int:
            return G(self.x * other, self.y * other)
        return G(self.x*other.x - self.y*other.y, self.x*other.y + self.y*other.x)

    __rmul__ = __mul__

    def norm(self):
        return self.x**2 + self.y**2

    def div(self, other):
        n = other.norm()
        t = self * G(other.x,-other.y)
        if t.x % n or t.y % n:
            return None
        return G(t.x//n, t.y//n)

    def roots(self):
        n = isqrt(self.norm())
        if n*n != self.norm():
            return
        x, y = isqrt((n+self.x)//2), isqrt((n-self.x)//2)
        if self.y < 0:
            y = -y
        r = G(x,y)
        if r*r == self:
            yield r
            if r.norm():
                yield -r

    def __str__(self):
        return f"({self.x},{self.y})"

rho, one = G(1,1), G(1)

def rational_prime(n):
    if n <= 2:
        return n == 2
    return n%2 == 1 and all(n%d for d in range(3,isqrt(n)+1,2))

def prime(t):
    if not t.x or not t.y:
        n = abs(t.x+t.y)
        return n%4 == 3 and rational_prime(n)
    return rational_prime(t.norm())

def disk(n):
    for x in range(-isqrt(n),isqrt(n)+1):
        m = isqrt(n-x*x)
        for y in range(-m,m+1):
            yield G(x,y)

def q(t):
    x,a,c = t
    return x*x + a*c

def minus(T,X):
    return tuple(t-x for t,x in zip(T,X,strict=True))

def valid_unit(D,s,l):
    # The larger complex modulus of s ± l sqrt(D) must exceed one.
    return s*s - D*l*l == one and (s.norm()>1 or D.norm()*l.norm()**2 > (1-s.norm())**2)

def get_unit(D,limit):
    for n in range(1,limit+1):
        for t in range(-n,n+1):
            for l in (G(n,t),G(t,n)):
                for s in (one + D*l*l).roots():
                    if valid_unit(D,s,l):
                        return s,l
    raise ValueError("No unit found within the supplied search radius. Pair undecided.")

def act(T,X,s,l):
    z,u,v = T
    x,a,c = X
    A,B,C,D = s+l*z,l*u,l*v,s-l*z
    return ((A*D+B*C)*x+B*D*c-A*C*a,
            A*A*a-2*A*B*x-B*B*c,D*D*c+2*C*D*x-C*C*a)

def check(T,r,p,unit=None,search=16):
    z,u,v = T
    D=q(T)
    if (z.norm()%2,u.norm()%2,v.norm()%2)!=(1,0,0) or list(D.roots()):
        raise ValueError("Requires odd z, even u and v, and nonsquare D.")
    if r.norm()!=2 or not prime(p) or p.norm()%2==0:
        raise ValueError("First Q must have norm 2 and second Q must be an odd Gaussian prime.")
    s,l = unit or get_unit(D,search)
    if not valid_unit(D,s,l):
        raise ValueError("Invalid or torsion unit.")
    h = D+r-p
    K = u*u*(h*h-4*D*r)
    if not K.norm():
        raise ArithmeticError("Unexpected zero relative norm")
    # N(w) <= |K| ((N(s)+1)/|D| + N(l))/8. All rounding is outwards.
    d = isqrt(D.norm())
    n = 1+isqrt(K.norm()-1)
    radius2 = n*(s.norm()+1+l.norm()*d)//(8*d)
    for w in disk(radius2):
        for y in (K+4*D*w*w).roots():
            a = (y+u*h).div(2*D)
            if a is None:
                continue
            x = (w+z*a).div(u)
            if x is None:
                continue
            c = (h-2*z*x-v*a).div(u)
            if c is None:
                continue
            X = (x,a,c)
            if (q(X),q(minus(T,X))) != (r,p):
                raise ArithmeticError("bad reconstruction")
            return (s,l),radius2,X
    return (s,l),radius2,None

def show(t):
    return " ".join(str(z) for z in t)

def self_test():
    T = (G(1),rho,G(1,-1))
    u = (G(2),G(1))
    assert q(T)==G(3)
    assert check(T,rho,G(3),u)[2] is not None
    assert prime(G(0,-3)) and not prime(G(5)) and not prime(G(2))
    assert prime(G(2,-1)) and prime(rho)
    for t in disk(100):
        assert t in (t*t).roots()
    n=0
    for T in [(one,rho,G(1,-1)),(one,-rho,-rho),(G(0,1),2*one,G(2,2)),
              (G(1,2),G(-1,1),G(1,1))]:
        D=q(T)
        if list(D.roots()):
            continue
        unit=get_unit(D,80)
        s,l=unit
        for r in [rho,-rho,G(1,-1),G(-1,1)]:
            # Independent first-coordinate witnesses outside the reduced box.
            for x in disk(20):
                X=x,one,r-x*x
                p=q(minus(T,X))
                if not prime(p):
                    continue
                n+=1
                _,_,W=check(T,r,p,unit)
                assert W is not None,(T,r,p)
                X1=act(T,X,s,l)
                assert X!=X1 and act(T,X1,s,-l)==X
                assert (q(X1),q(minus(T,X1)))==(r,p)
    print(n,"direct witnesses recovered and orbit identities checked")
    T=(one,rho,G(1,-1))
    count=total=0
    for p in disk(100):
        if p.norm()%2==0 or not prime(p):
            continue
        total+=1
        count+=check(T,rho,p,u)[2] is not None
    print("T",show(T),"r",rho,"odd primes of norm <= 100:",total,"match:",count)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test',action='store_true')
    parser.add_argument('--target',type=int,nargs=6,metavar=('Z','Zi','U','Ui','V','Vi'))
    parser.add_argument('--first',type=int,nargs=2,default=(1,1))
    parser.add_argument('--second',type=int,nargs=2,default=(3,0))
    parser.add_argument('--unit',type=int,nargs=4,metavar=('S','Si','L','Li'))
    parser.add_argument('--search',type=int,default=16)
    args=parser.parse_args()
    if args.test:
        if not __debug__:
            parser.error("Run the self-test without -O")
        self_test()
    else:
        T=tuple(G(*args.target[j:j+2]) for j in (0,2,4)) if args.target else (one,rho,G(1,-1))
        r,p=G(*args.first),G(*args.second)
        unit=(G(*args.unit[:2]),G(*args.unit[2:])) if args.unit else None
        try:
            unit,bound,X=check(T,r,p,unit,args.search)
        except ValueError as exc:
            parser.error(str(exc))
        print("T",show(T),"D",q(T),"Q values",r,p)
        print("unit (s,l)",show(unit),"N(w) bound",bound)
        if X is None:
            print("No match for this ordered pair of Q values.")
        else:
            print("X",show(X),"T-X",show(minus(T,X)))
            Y=act(T,X,*unit)
            print("next X",show(Y),"T-X",show(minus(T,Y)))
