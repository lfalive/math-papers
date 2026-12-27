"""Rational lower bounds for separated and terminal batches. See Separated.md."""
from math import comb as C
from pathlib import Path
from Deletion import system
from Check import check, Q, root
from Lower import ROWS, cube_root

# Minimum length of the small-side list, E,D^2,O,R,T,G,P as in Separated.md.
GENERAL = {
    16:(357,168,54344,34500,290,378,629,54344),
    17:(639,82,11700,8500,135,177,339,11700),
    18:(1164,40,2618,2061,65,84,174,2618),
}
TERMINAL = {
    16:(368,165,51867,33688,280,369,587,51867),
    17:(654,81,11689,8240,123,177,307,7724),
    18:GENERAL[18],
}
# Previous number of targets and the two bounds, in thousandths, from Joint.
PAIR = {16:(10,1563,3096),17:(12,1751,3843),18:(15,1922,4539)}
CASES = {(k,short):n+int(short)
         for k,n in ((16,10),(17,13),(18,16)) for short in (False,True)}


def separated_system(k,short):
    n = CASES[k,short]
    m0,E,D2,O,R,T,G,P = (TERMINAL if short else GENERAL)[k]
    _,m,_,_,_,_,full,t,b,_,gm,bt,_ = ROWS[k]
    gamma,beta = Q(gm,1000),Q(bt,1000)
    K = Q(10**6,m0)
    if short:
        l,c1,c2 = PAIR[k]
        assert l<=n
        ratio = Q(n-2,l-2)
        def gram(d):
            return ratio*Q(c1,1000)
        Z = ratio**2*Q(c2,1000)
    else:
        def off(j):
            return min(Q(full)*Q(m,10**6)*j*(j-1),Q((t*j+b)*(j-1),1000))
        def gram(d):
            return root((gamma+(1-gamma)/d)*((n-1)*beta+off(n-1)))+beta/2
        Z = gram(n-1)+(off(n-1)+off(n))/2

    p3 = Q((n-1)//2+n-2,3*C(n-1,2))
    p4 = Q(3,n-3)
    A = O+K*G*(K+G)/10**6
    assert 2*P>=D2 and A<=D2 and G*T<=K*E and 0<=p3<=1 and 0<=p4<=1
    q,e = Q(R,4),Q(3*E,8)
    J = root(K*P*R)/16
    U = (K*R/4+3*Q(cube_root((K*G)**2*P),4)+p3*K*T/8)/16
    L = ((6+2*p4)*D2+(30-2*p4)*A)/256
    H = (((6+2*p4)*K*E+(30-2*p4)*G*T)/108
         +2*root(cube_root(D2**2*P)*K*T)/3)*9/64

    def moments(s,z,mu):
        z0,z1 = z[1]
        s.ge(gram(n-1)-mu[1],gram(1)*mu[1]-z0,Z-z0-z1)
        z0,z1,z2 = z[2]
        s.ge(q-mu[2],q*mu[2]-z0,J-z0-z1,U-z0-2*z1-z2)
        z0,z1,z2,z3 = z[3]
        s.ge(e-mu[3],e*mu[3]-z0,L-z0-2*z1-z2,H-z0-3*z1-3*z2-z3)

    a = 2**(19-k)
    scales = (0,5,35*a,15*a)
    units = (0,Q(4,m),Q(48,10**6),Q(48,10**6))
    assert max(gram(n-1),q/(2*a),e/(2*a))<=20
    assert Z<=5*scales[1]**2 and U<=5*scales[2]**2 and H<=5*scales[3]**2
    return system(n,scales,units,(1,2*a,2*a),gram,q,e,moments)


def name(k,short):
    return ('terminal' if short else 'separated')+str(k)+'.txt'


def verify():
    for (k,short),n in CASES.items():
        s = separated_system(k,short)
        src = Path(__file__).with_name(name(k,short))
        cert = list(map(int,src.read_text('ascii').split()))
        bound = check(s,cert)
        print(src.name,n,s.size,len(s.blocks),len(cert)-1,bound*10**9//1)
        assert bound>=Q(1,10000)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
