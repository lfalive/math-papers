"""The last 96 even targets in band 18. See Window18.md."""
from math import comb as C
from pathlib import Path
from Check import check, root, Q
from Lower import cube_root
from Deletion import system


def window_system():
    n,m = 18,2328
    m0,E,D2,O,R,T,G,P = 1205,Q('39.01'),2504,1971,Q('51.1'),84,148,1557
    def gram(d):
        assert 1<=d<=17
        return Q('1.218') if d==17 else Q('1.322')
    Z = Q('2.030')
    K = Q(10**6,m0)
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

    scales = (0,5,70,30)
    units = (0,Q(4,m),Q(48,10**6),Q(48,10**6))
    assert max(gram(n-1),q/4,e/4)<=20
    assert Z<=5*scales[1]**2 and U<=5*scales[2]**2 and H<=5*scales[3]**2
    return system(n,scales,units,(1,4,4),gram,q,e,moments)


def verify():
    s = window_system()
    src = Path(__file__).with_name('window18.txt')
    cert = list(map(int,src.read_text('ascii').split()))
    bound = check(s,cert)
    print('PASS',s.size,len(s.blocks),len(cert)-1,bound*10**9//1)
    assert bound>=Q(1,10000)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
