"""Check both mixed profiles using the same 19-row harmonic certificate.
Only the standard library is needed. See Mixed.md for the proof.
"""
from itertools import product
from pathlib import Path
from Slice import Q, N, M, ALPHA, gram, root, system, check


def counts(n,c):
    colors = [(1,1)]*(n-c)+[(1,2)]*c
    total = 0
    for x in product(*colors):
        if n == 3:
            for j in range(3):
                a,b,t = x[j],x[(j+1)%3],x[(j+2)%3]
                total += (2*a-b-t)%3 == 0
                total += (2*a+b-t-sum(colors[j]))%3 == 0
        else:
            for j in (1,2,3):
                total += (2*(x[0]+x[j])-sum(x))%3 == 0
    return total


def arithmetic():
    b = ALPHA
    K = Q(10**6,M)
    E,D,G,T,P = map(Q,('9.401','127.04','44.151','18.20','69.12'))
    assert Q(4275-18,4275)>=b
    assert [(counts(3,c),counts(4,c)) for c in (1,2)] == [(20,24),(14,20)]

    # The cap gram(d) covers a mixed incoming row and at most one other mixed row.
    for d in range(1,19):
        assert gram(d)*b**2 >= 4+Q(1,d)
    for c in (1,2):
        a = N-c
        # Red to mixed, both conditional directions in the second estimate.
        xc = (a-1)*(Q('.137')*a+Q('.131'))
        assert Q('.5')+root(Q('.25')+xc)+c-1+Q('.0361') <= 8
        assert (root(a+a*(a-1)*G/K)+c)**2 <= 4*40*b**3
        # Incoming red with k old mixed rows. Reduce the ordinary goal count.
        beta = Q('.485')
        amp = (a-1)*beta+(a-1)*(a-2)*Q('.09')+Q('.0065')
        assert root((Q('.378')+Q('.622')/(a-1))*amp)+beta/2+2*Q('.0284') <= gram(18)*b**2
        for d in range(1,19):
            for k in range(1,min(c,d)+1):
                v = d-k
                red = Q(0)
                if v:
                    gamma = Q('.378')
                    red = root((gamma+(1-gamma)/v)*amp)+beta/2+2*Q('.0284')
                assert v*red+4*k <= d*gram(d)*b**2
    assert 5**2 <= 40*b**3
    x = 18**2*Q('.09')+Q('.0065')
    assert (root(gram(18)*b**2+x)+2*root(Q('.0284')))**2 <= 40*b**3

    # Pure supports use the 18-row argument with the new trimming factor.
    q = Q('12.65')
    assert q <= 13*b**3 and K*P*q <= 476**2*b**10
    assert (2490*b**4-K*q/4-K*T/24)**3 >= Q(3,4)**3*(K*G)**2*P
    assert E <= Q('9.73')*b**4
    assert (8*D+28*(Q('117.29')+K*G*(K+G)/10**6)) <= 36*129*b**6
    assert (2*K*E+7*G*T)/36+3*root(D*K*T)/4 <= 875*b**5

    # Supports containing at least one mixed row.
    u,v = Q(20,48),Q(24,48)
    assert u*T <= Q('7.8')*b**3
    assert u**4*K*D*T <= 140**2*b**10 and u*u*K*T <= 800*b**4
    assert v*E <= Q('4.89')*b**4
    assert v*v*D <= 34*b**6 and v*v*K*E <= 590*b**5


def moments(s,h,z,mu):
    z0,z1 = z[1]
    s.ge(gram(18)-mu[1],gram(1)*mu[1]-z0,40-z0-z1)

    def cap(r,pure,mixed):
        # A uniform (r+1)-set contains a designated mixed label with
        # probability (r+1)/19. Extra mixed supports only lower the cap.
        assert mixed<=pure
        return pure-Q(r+1,N)*(pure-mixed)

    z0,z1,z2 = z[2]
    s.ge(cap(2,13,Q('7.8'))-mu[2],Q('12.65')/ALPHA**3*mu[2]-z0,
         cap(2,476,140)-z0-z1,cap(2,2490,800)-z0-2*z1-z2)
    z0,z1,z2,z3 = z[3]
    s.ge(cap(3,Q('9.73'),Q('4.89'))-mu[3],Q('9.401')/ALPHA**4*mu[3]-z0,
         cap(3,129,34)-z0-2*z1-z2,cap(3,875,590)-z0-3*z1-3*z2-z3)


def verify():
    arithmetic()
    cert = list(map(int,Path(__file__).with_name('slice.txt').read_text('ascii').split()))
    s = system(0,inputs=moments)
    lower = check(s,cert)
    assert lower >= Q(1,10000)
    print('PASS',s.size,len(s.blocks),len(cert)-1,lower*10**9//1)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
