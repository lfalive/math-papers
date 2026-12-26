"""Explicit witnesses for the identity class, with exact Gaussian arithmetic.

Only a successful witness decides existence. Outside the checked region a
failed search in the finite family gives no negative conclusion.
"""
from argparse import ArgumentParser
from math import isqrt
from FixedPair import G, one, rho, q, minus, prime, rational_prime, disk, show

zero, i = G(0), G(0,1)
units = (one, i, -one, -i)

def quotient(x,y):
    """Nearest Gaussian integer, with ties rounded upwards."""
    a=x*G(y.x,-y.y)
    n=y.norm()
    if not n:
        raise ZeroDivisionError
    return G((2*a.x+n)//(2*n),(2*a.y+n)//(2*n))

def shear(T,k):
    z,u,v=T
    return z-u*k,u,v+2*z*k-u*k*k

def action(T,kind,k):
    z,u,v=T
    if kind=='shear':
        return shear(T,k)
    if kind=='transpose':
        return z,v,u
    rev=G(k.x,-k.y)
    if kind=='scale':
        return k*z,k*u,k*v
    if kind=='off':
        return z,k*u,rev*v
    raise ValueError(kind)

def quarter(z):
    for k in units:
        t=z*k
        if t.x>0 and t.y>=0:
            return k
    raise ValueError('zero has no quadrant')

def exceptional(T):
    z,u,v=T
    return z.norm()%2==1 and u.norm()%2==0 and v.norm()%2==0

def normalize(T):
    if not exceptional(T):
        raise ValueError('Requires z odd, u and v even modulo 1+i.')
    undo=[]
    def move(kind,k):
        nonlocal T
        T=action(T,kind,k)
        undo.append((kind,-k if kind=='shear' else G(k.x,-k.y)))
    while T[1].norm():
        move('shear',quotient(T[0],T[1]))
        if T[2].norm()>=T[1].norm():
            break
        move('transpose',one)
    if T[1]==zero:
        move('shear',-quotient(T[2],2*T[0]))
    move('scale',quarter(T[0]))
    if T[1]!=zero:
        move('off',quarter(T[1]))
    return T,undo

def options(limit=81):
    for swap in (False,True):
        for x in sorted(disk(limit),key=G.norm):
            for a in units:
                c=(rho-x*x)*G(a.x,-a.y)
                yield (x,c,a) if swap else (x,a,c)

def solve(T):
    V,undo=normalize(T)
    for rank,W in enumerate(options(),1):
        p=q(minus(V,W))
        if p.norm()>2**26 or not rational_prime(p.norm()):
            continue
        X=W
        for kind,k in reversed(undo):
            X=action(X,kind,k)
        Y=minus(T,X)
        if q(X).norm()!=2 or q(Y).norm()!=p.norm() or not prime(q(X)) or not prime(q(Y)):
            raise ArithmeticError('reconstruction failed')
        return V,rank,X,Y
    return V,None,None,None

def reference(R):
    """Independent disk enumeration, trial division, no primality table."""
    zs=[z for z in disk(R) if z.x>0 and z.y>=0 and z.norm()%2]
    us=[u for u in disk(2*R) if u.x>0 and u.y>=0 and not u.norm()%2]
    opts=list(options())
    total=triangular=trials=most=0
    for z in zs:
        for u in [zero]+us:
            if u==zero:
                limit=2*z.norm()
            elif 2*z.norm()>u.norm():
                continue
            else:
                limit=4*R**2//u.norm()
            for v in disk(limit):
                T=z,u,v
                if v.norm()%2 or v.norm()<u.norm() or q(T).norm()>R**2:
                    continue
                total+=1
                triangular+=int(not u.norm())
                for k,W in enumerate(opts,1):
                    n=q(minus(T,W)).norm()
                    if n<=2**26 and rational_prime(n):
                        assert q(W)==rho
                        trials+=k
                        most=max(most,k)
                        break
                else:
                    raise AssertionError(T)
    return total,triangular,trials,most

def test():
    assert reference(32)==(4545,717,10831,18)
    hard=G(15,60),zero,G(-83,-23)
    assert next(j for j,W in enumerate(options(),1) if rational_prime(q(minus(hard,W)).norm()))==1015
    trials=0
    for T in [(one,rho,G(1,-1)),(G(3,-2),zero,G(24,2)),
              (G(10,25),G(35,15),G(-28,-30)),(G(0,-1),zero,zero)]:
        assert exceptional(T)
        for a in units:
            for b in units:
                for k in [zero,G(-1,7),G(10**22,-10**30)]:
                    V=action(action(T,'scale',a),'off',b)
                    V=action(shear(V,k),'transpose',one)
                    V=shear(V,k)
                    W,rank,X,Y=solve(V)
                    assert rank and X and Y and q(W).norm()==q(T).norm()
                    assert all(x+y==v for x,y,v in zip(X,Y,V,strict=True))
                    trials+=1
    print('R=32 independent enumeration 4545, reconstructed',trials,'splittings')

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--target',nargs=6,type=int,metavar=('Z','Zi','U','Ui','V','Vi'))
    ap.add_argument('--test',action='store_true')
    args=ap.parse_args()
    if args.test:
        if not __debug__:
            ap.error('Run without -O')
        test()
    else:
        T=tuple(G(*args.target[j:j+2]) for j in (0,2,4)) if args.target else (one,rho,G(1,-1))
        if not exceptional(T):
            ap.error('Requires z odd and both u,v even modulo 1+i')
        V,rank,X,Y=solve(T)
        print('T',show(T),'Q',q(T),'N(Q)',q(T).norm())
        print('representative',show(V))
        if X is None:
            print('Inconclusive. No witness within this search.')
        else:
            print('option',rank,'X',show(X),'Y',show(Y))
            print('Q(X)',q(X),'Q(Y)',q(Y))
