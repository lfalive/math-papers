"""One-sided integer certificate for the two simultaneous length conditions."""
if not __debug__:
    raise RuntimeError("Run this verification without -O.")
from fractions import Fraction as Q
from verify import S, M, table, up, logbounds
from array import array

def linear():
    # Lower and upper bounds on s f(s)/(2 exp(gamma)), s F(s)/(2 exp(gamma)).
    f = array('Q',[0])*(2*M+1)
    # Normalize F before building its upper and lower arrays.
    g = array('Q',[S])*(2*M+1)
    F, G = f[:], g[:]
    for j in range(2*M, 6*M):
        t = j-M
        f.append(f[-1] + g[t]//(t+1))
        F.append(F[-1] + up(G[t+1],t))
        g.append(g[-1] + f[t]//(t+1))
        G.append(G[-1] + up(F[t+1],t))
    return f,G

def calc(v, f, g, a, b, d, e):
    # All four inputs in thousandths.
    n = 100000
    lower = 2000*f[(d*M)//a]//d
    mid = 0
    single = 0
    for j in range(n):
        x = a*n + (b-a)*j
        y = x+b-a
        t = up((d*n-x)*M,n*a)
        mid += up(1000*(b-a)*n*g[t],x*(d*n-y))
        u = up((1000*n-x)*M,n*b)
        single += up(1000000*(b-a)*n*(v[u-M]-S),e*x*(1000*n-x))
    zero = up(2000*(v[up(1000*M,b)-M]-S-logbounds(Q(1000,b)-1)[0]),e)
    margin = lower-mid-zero-single
    print(a,b,d,e,lower,mid,zero,single,'>=',margin,'/',S)
    return margin

if __name__ == '__main__':
    f,g = linear()
    v = table()
    assert calc(v,f,g,92,299,473,472)>S//2500
    assert calc(v,f,g,92,299,473,473)>S//250
