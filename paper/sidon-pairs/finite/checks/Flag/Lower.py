"""Uniform subsets in bands 16, 17, 18. Verification uses no solver.
Read Lower.md for the exact input sources and probabilistic argument.
"""
from pathlib import Path
from Check import Q,check,root
from Slice import system

# k, size, minimum length, E, D, T, R, G, excess threshold and budget
# in thousandths, and the WholeRows values pi, gamma, beta, P.
ROWS = {
    16:( 9, 714,'78.285','97.122','161.1','145.3','321.532',177,132,38,411,547,5954),
    17:(11,1278,'38.649','48.042', '79.4', '68.3','169.388',168,108,33,401,522,1376),
    18:(14,2328,'19.024','23.176', '37.9', '32.6', '87.194',150,150,30,395,507, 304),
}


def cube_root(x):
    lo,hi = 0,10**6
    assert 0<x<=hi**3
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**3>=x:
            hi = mid
        else:
            lo = mid
    assert hi**3>=x
    return hi


def lower_system(k):
    n,m,E,D,T,R,G,t,b,p,g,v,P = ROWS[k]
    E,D,T,R,G = map(Q,(E,D,T,R,G))
    pi,gamma,beta = [Q(u,1000) for u in (p,g,v)]
    K = Q(10**6,m)
    al = Q(m-2*(n-1),m)
    assert 0<al<=1 and 2*P>=D**2 and K*E>=G*T
    def off(j):
        return min(G/K*j*(j-1),Q((t*j+b)*(j-1),1000))
    def gram(d):
        assert 1<=d<n
        z = (gamma+(1-gamma)/d)*((n-1)*beta+off(n-1))
        return (root(z)+beta/2+2*pi)/al**2

    q = R/al**3
    e = E/al**4
    X = (off(n-1)+off(n))/2
    Z = (root(al**2*gram(n-1)+X)+2*root(pi))**2/al**3
    J = root(K*P*R)/al**5
    U = (K*R/4+3*Q(cube_root((K*G)**2*P),4)+K*T/24)/al**4
    H = ((2*K*E+7*G*T)/36+3*D*root(K*T)/4)/al**5
    L = D**2/al**6
    def moments(s,_,z,mu):
        z0,z1 = z[1]
        s.ge(gram(n-1)-mu[1],gram(1)*mu[1]-z0,Z-z0-z1)
        z0,z1,z2 = z[2]
        s.ge(q-mu[2],q*mu[2]-z0,J-z0-z1,U-z0-2*z1-z2)
        z0,z1,z2,z3 = z[3]
        s.ge(e-mu[3],e*mu[3]-z0,L-z0-2*z1-z2,H-z0-3*z1-3*z2-z3)

    a = 2**(19-k)
    scales = (0,5,35*a,15*a)
    units = (0,Q(4,m),Q(48,10**6),Q(48,10**6))
    # The implementation stores the means as mu[1], mu[2]/(2a), mu[3]/(2a).
    assert max(gram(n-1),q/(2*a),e/(2*a)) <= 20
    assert Z <= 4*scales[1]**2 and U <= 4*scales[2]**2 and H <= 4*scales[3]**2
    return system(0,inputs=moments,N=n,SCALE=scales,UNIT=units,gram=gram,
                  triple_cap=q,quad_cap=e,mean_scales=(1,2*a,2*a))


def verify():
    for k in ROWS:
        s = lower_system(k)
        src = Path(__file__).with_name(f'lower{k}.txt')
        cert = list(map(int,src.read_text('ascii').split()))
        bound = check(s,cert)
        print(k,ROWS[k][0],s.size,len(s.blocks),len(cert)-1,bound*10**9//1)
        assert bound >= Q(1,1000)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
