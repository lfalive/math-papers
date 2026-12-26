"""Construct irreducible summands in Z[sqrt(-5)][[X]] by the full ideal test.

Coordinates (x,y) mean x+y*sqrt(-5). Uses only the Python standard library.
The input is the constant and linear coefficient of an otherwise arbitrary
formal series f. On success g is explicit and the second summand is f-g.
A failed bounded search is inconclusive. Trial division suits modest inputs.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from math import gcd, isqrt


@dataclass(frozen=True, slots=True)
class Z:
    x: int
    y: int = 0

    def __add__(self, b):
        return Z(self.x+b.x, self.y+b.y)

    def __neg__(self):
        return Z(-self.x, -self.y)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        return Z(self.x*b.x-5*self.y*b.y, self.x*b.y+self.y*b.x)

    def norm(self):
        return self.x*self.x + 5*self.y*self.y

    def quotient(self, b):
        n = b.norm()
        if not n:
            raise ZeroDivisionError()
        w = self*Z(b.x, -b.y)
        if w.x % n or w.y % n:
            return None
        return Z(w.x//n, w.y//n)

    def __str__(self):
        return f"({self.x},{self.y})"


def divisors(n):
    """Rational primes and their exponents in a positive integer."""
    if n < 1:
        raise ValueError('expected a positive norm')
    p = 2
    while p*p <= n:
        if n%p == 0:
            e = 0
            while n%p == 0:
                e += 1
                n //= p
            yield p, e
        p = 3 if p == 2 else p+2
    if n > 1:
        yield n, 1


def blocks(a):
    """One (rational prime, ideal exponent, nonprincipal flag) per prime ideal.
    A split pair is not oriented. Its two exponents, not its labels, matter.
    """
    content = gcd(a.x, a.y)
    for p, e in divisors(a.norm()):
        if p in (2, 5):
            yield p, e, p == 2
        elif pow(-5, (p-1)//2, p) != 1:
            # Inert, so N((p)) = p^2.
            if e % 2:
                raise ArithmeticError('odd inert exponent in an element norm')
            yield p, e//2, False
        else:
            # The smaller valuation is exactly the p-adic order of the content.
            t = 0
            while content % p == 0:
                content //= p
                t += 1
            if t*2 > e:
                raise ArithmeticError('inconsistent split valuations')
            for j in (t,e-t):
                if j:
                    yield p, j, p % 5 in (2,3)


@lru_cache(maxsize=32768)
def profile(a):
    """Return (Shape, Slim, irreducible). Zero is outside both ideal tests."""
    if a.norm() <= 1:
        return False,False,False
    factors = list(blocks(a))
    if len(factors) == 1:
        _,e,bad = factors[0]
        return True,True,e == (2 if bad else 1)
    if len(factors) == 2 and all(bad and e%2 for _,e,bad in factors):
        return True,any(e == 1 for _,e,_ in factors),all(e == 1 for _,e,_ in factors)
    return False,False,False


def index(a,b):
    """Index of (a,b) via the maximal minors of [a,wa,b,wb], w^2=-5."""
    return gcd(a.norm(),b.norm(),a.x*b.y-b.x*a.y,a.x*b.x+5*a.y*b.y)


def disk(bound):
    if bound < 0:
        raise ValueError('negative norm bound')
    for y in range(-isqrt(bound//5), isqrt(bound//5)+1):
        width = isqrt(bound-5*y*y)
        for x in range(-width,width+1):
            yield Z(x,y)


def choose_u(a,b,c):
    """f(0)=a+b, f_1=c, g(0)=b. Return (g_1, extra monomial degree or 0)."""
    if not profile(a)[0] or not profile(b)[0]:
        raise ValueError('need two nonzero constants of the required shape')
    jump = 0
    if a.norm()%2 == b.norm()%2 == 0 and c.norm()%2:
        d = next(e for p,e in divisors(b.norm()) if p == 2)
        jump = d+1

    # Keep the linear coefficient short when possible. CRT supplies the
    # general construction when these inexpensive choices fail.
    if jump:
        short = [Z(0)]
    else:
        short = [Z(0),Z(1),Z(-1),Z(2),Z(-2),Z(0,1),Z(0,-1)]
    for t in short:
        if index(a,c-t)==1 and index(b,t)==(2**(jump-1) if jump else 1):
            verify(a,b,c,t,jump)
            return t,jump

    # Satisfy the local conditions by coordinate CRT at rational primes.
    # For p>=5 at most three integer residues are forbidden.
    constraints = sorted({p for p,_ in divisors(a.norm())} |
                         {p for p,_ in divisors(b.norm())})
    u = Z(0)
    period = 1
    for p in constraints:
        if p == 2 and jump:
            period = 2**(jump//2)
            continue
        choices = (Z(i) for i in range(4)) if p >= 5 else (
            Z(x,y) for x in range(p) for y in range(p))
        t = next(q for q in choices if index(a,c-q)%p and index(b,q)%p)
        inv = pow(period,-1,p)
        u += Z(period*((t.x-u.x)*inv%p), period*((t.y-u.y)*inv%p))
        period *= p
    u = Z(*((a+period//2)%period-period//2 for a in (u.x,u.y)))
    verify(a,b,c,u,jump)
    return u,jump


def verify(a,b,c,u,jump):
    if not profile(a)[0] or not profile(b)[0] or index(a,c-u)!=1:
        raise ArithmeticError('first block or linear coefficient failed')
    if jump == 0:
        if index(b,u)!=1:
            raise ArithmeticError('second linear coefficient failed')
        return
    d = jump-1
    if (d<=0 or b.norm()%(2**(d+1)) != 2**d or u.norm()%2**d or
            index(b,u)!=2**d):
        raise ArithmeticError('ramified lifting test failed')


def solve(z,c,limit):
    """Minimize the norm of the smaller *nonzero* block, up to limit."""
    for b in sorted(disk(limit),key=Z.norm):
        if not profile(b)[0]:
            continue
        a = z-b
        if profile(a)[0]:
            u,jump = choose_u(a,b,c)
            return a,b,u,jump
    return None


def direct(a,trial):
    """Independent, by enumerating all nonunit element divisors up to sign."""
    n = a.norm()
    if n<=1:
        return False,False,False
    ds = []
    atomic = True
    for b in trial:
        if b.norm()>n:
            break
        if n%b.norm():
            continue
        c = a.quotient(b)
        if c is None:
            continue
        ds.append(b)
        if c.norm()>1 and index(b,c)==1:
            atomic = False
    slim = all(index(x,y)>1 for i,x in enumerate(ds) for y in ds[:i])
    return atomic,slim,len(ds)==1


def self_test():
    trial = sorted((b for b in disk(2048) if b.norm()>1 and
                    (b.x>0 or (b.x==0 and b.y>0))),key=Z.norm)
    checked = 0
    for a in disk(2048):
        if profile(a)!=direct(a,trial):
            raise AssertionError((a,profile(a),direct(a,trial)))
        checked += 1
    for a,wanted in ((Z(27),(True,False,False)),(Z(9),(False,False,False)),
                     (Z(3),(True,True,True)),(Z(4),(True,True,False))):
        if profile(a)!=wanted:
            raise AssertionError(a)
    # Check all pairs including the ramified exception, even if the
    # minimum-norm search would have returned a different witness.
    constants = [a for a in disk(32) if profile(a)[0]]
    lifts = jumps = 0
    for a in constants:
        for b in constants:
            for c in disk(8):
                _,j = choose_u(a,b,c)
                jumps += bool(j)
                lifts += 1
    if not jumps or solve(Z(1),Z(0),1) is not None:
        raise AssertionError('missing edge case')
    for z in disk(128):
        ans = solve(z,Z(1),256)
        if ans is None or ans[0]+ans[1]!=z:
            raise AssertionError(z)
        if any(profile(z-b)[0] and profile(b)[0] for b in disk(ans[1].norm()-1)):
            raise AssertionError(('missed smaller pair',z,ans))
    # Both a negative bounded search and an attained endpoint.
    hard = Z(128,185)
    if profile(hard)[0] or solve(hard,Z(1),45) is not None:
        raise AssertionError('unexpected short pair')
    pair = solve(hard,Z(1),46)
    if pair is None or pair[1].norm()!=46:
        raise AssertionError('missed norm 46')
    # Cross-check the endpoint without using prime ideal factorization.
    # Only the first flag is needed. A coprime nonunit factorization
    # always has a factor of norm at most sqrt(N), up to sign.
    def direct_shape(a):
        if a.norm()>2048**2:
            raise AssertionError('insufficient trial disk')
        return direct(a,trial)[0]
    small = {b for b in disk(46) if direct_shape(b) and direct_shape(hard-b)}
    if direct_shape(hard) or small!={Z(-1,3),Z(1,-3)}:
        raise AssertionError(('bad direct endpoint',small))
    print('D5 profiles',checked,'lifts',lifts,'ramified',jumps,
          'minimal pairs',len(list(disk(128))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('z',type=int,nargs='*',help='x y for the constant term')
    parser.add_argument('--linear',nargs=2,type=int,default=(0,0),metavar=('X','Y'))
    parser.add_argument('--limit',type=int,default=4096,help='norm bound on smaller constant')
    parser.add_argument('--test',action='store_true')
    opts = parser.parse_args()
    if opts.test:
        self_test()
        return
    if len(opts.z)!=2 or opts.limit<0:
        parser.error('give two integer coordinates and a nonnegative norm bound')
    z,c = Z(*opts.z),Z(*opts.linear)
    print('Coordinates (x,y) mean x + y*sqrt(-5).')
    print('f_0 =',z,'f_1 =',c)
    if z.norm():
        print('prime ideal data (p, exponent, nonprincipal)',list(blocks(z)))
        print('Shape, Slim, irreducible',profile(z))
    result = solve(z,c,opts.limit)
    if result is None:
        print('No nonzero block pair within this bound. The search is inconclusive.')
        if not z.norm() or profile(z)[1]:
            print('The whole fiber follows independently from the zero or Slim case.')
        return
    a,b,u,jump = result
    print('minimum norm among nonzero block pairs =',b.norm())
    print('g =',b,'+',u,'* X',f'+ X^{jump}' if jump else '')
    print('h = f - g, h_0 =',a,'h_1 =',c-u)
    print('Verification passed for both blocks and lifting conditions.')


if __name__=='__main__':
    main()
