"""Rational certificate via harmonic coordinates on subsets of row labels.
Run with Python's standard library and assertions on. See Slice.md.
"""
from math import comb as C
from pathlib import Path
from Check import Program, Linear, Q, SCALE, UNIT, HH, root, check

N = 19
M = 4222
ALPHA = Q(M-2*(N-1), M)


def gram(d):
    if d <= 0:
        return Q(0)
    gamma = Q([378,378,375,369,365,362,361,360,359,358,357,356,355,355,354,354][min(d,16)-1], 1000)
    beta = Q('.485')
    amp = (gamma + (1-gamma)/d) * (18*beta + 18*17*Q('.09') + Q('.0065'))
    return (root(amp) + beta/2 + 2*Q('.0284')) / ALPHA**2


def mean_cap(h):
    a = gram(18)
    if h <= 1:
        return a
    l = N-h
    # Omit one of the 17 outside goals, then average over the omission.
    both = Q(17*HH[min(h-1,17)],16000)/ALPHA**2
    return min(a, (h*(h-1)*both + 2*h*l*gram(h) + l*(l-1)*gram(l-1))/(N*18))


def moments(s,h,z,mu):
    K = Q(10**6,M)
    al = ALPHA
    T = Q('18.20')
    t = Q(h,N)
    ka = (1-t)*K + t*Q(10**6,4444)
    pair = mean_cap(h)
    X = (18**2*Q('.09')+Q('.0065'))*ka/K
    Z1 = (root(pair*al**2 + X) + 2*root(Q('.0284')))**2/al**3
    z0,z1 = z[1]
    s.ge(pair-mu[1], gram(1)*mu[1]-z0, Z1-z0-z1)

    # Phase19 and PhaseBounds in the full set of labels.
    q = (Q('11.80')+Q('.85')*t)/al**3
    J = root(ka*Q('57.68')/al**7*q)
    assert Q('35.15') >= Q('32.5')+Q(45,17)
    assert Q('.057') >= Q(9+17,3*C(18,2))
    cubic = Q(1)
    rad = (K*Q('35.15'))**2*Q('58.4')
    while cubic**3 < rad:
        cubic *= 2
    left = Q(0)
    for _ in range(40):
        v = (left+cubic)/2
        if v**3 < rad:
            left = v
        else:
            cubic = v
    assert cubic**3 >= rad
    U = (ka*Q('12.65')/4 + 3*cubic/4 + Q('.057')*K*T/8)/al**4
    z0,z1,z2 = z[2]
    s.ge(q-mu[2], Q('12.65')/al**3*mu[2]-z0, J-z0-z1, U-z0-2*z1-z2)

    assert Q('35.313') >= Q('32.5')+Q(45,16)
    assert Q('6.375') == 6+2*Q(3,16)
    B = root(ka*T*(2*Q('102.3')+Q('1.2')**3*Q('57.52'))/Q('3.6'))
    H = ((Q('6.375')*ka*Q('9.401')+30*Q('35.313')*T)/144+3*B/4)/al**5
    ds = Q('95.51')+Q('31.53')*t
    off = Q('87.24')+Q('30.05')*t
    G = Q('44.151')
    exc = K*G*(K+G)/10**6
    assert ds>=off+exc
    D = (8*ds+28*(off+exc))/(36*al**6)
    E = (Q('8.036')+Q('1.365')*t)/al**4
    z0,z1,z2,z3 = z[3]
    s.ge(E-mu[3], Q('9.401')/al**4*mu[3]-z0,
         D-z0-2*z1-z2, H-z0-3*z1-3*z2-z3)
    assert Z1 < 40 and J < 500 and U < 2600 and D < 130 and H < 900 and q < 14


def weight(d,j,k,N):
    if min(d-j,N-d) < k:
        return Q(0)
    return Q(C(N-d,k), C(d-j,k))


def normalize(x):
    """Choose a rational number between sqrt(x)/2 and sqrt(x)."""
    assert x > 0
    q = Q(1)
    while q*q > x:
        q /= 2
    while 4*q*q <= x:
        q *= 2
    return q


def system(h, inputs=moments, *, N=N, SCALE=SCALE, UNIT=UNIT, gram=gram,
           triple_cap=Q('12.65')/ALPHA**3, quad_cap=Q('9.401')/ALPHA**4,
           mean_scales=(1,1,1)):
    # The default parameters give the full band 19 system.
    assert N>=9 and len(mean_scales)==3
    assert 0 <= h <= N
    s = Program()
    g = s.var(N+1, True)
    x = {d:s.var(5,True) for d in range(1,N)}
    mu = [None] + [a*w for a,w in zip(s.var(3),mean_scales)]
    s.eq(g[0]-1, g[1]-1)
    z = {r:[0]*(r+1) for r in range(1,4)}
    a,b = {},{}
    mass,corr = {},{}
    for j in range(4):
        for d in range(max(1,j),N):
            mass[d,j] = corr[d,j] = Linear(0)
        for r in range(max(1,j),4):
            for d in range(r,N):
                a[r,d,j] = b[r,d,j] = Linear(0)

        for k in range(5-j):
            # Harmonic degree k in the labels outside the endpoint set U.
            rr = range(max(1,j,j+k-1),4)
            dd = range(max(1,j+k),min(N,N-k+1))
            gramF = {}
            adjF = {}
            for r in rr:
                for t in rr:
                    if t<=r:
                        gramF[t,r] = gramF[r,t] = s.var()
                w = weight(r+1,j,k,N)
                adjF[r] = normalize(w)
                z[r][j] += gramF[r,r]*(SCALE[r]**2*w/adjF[r]**2)

            norm, adj, joint, cross = {}, {}, {}, {}
            for d in dd:
                norm[d] = s.var()
                w = C(d,j)*weight(d,j,k,N)
                adj[d] = normalize(w)
                mass[d,j] += norm[d]*(w/adj[d]**2)
                if d+1 in dd:
                    joint[d] = s.var()
                for r in rr:
                    cross[d,r] = s.var()
                    if d>=r:
                        term = cross[d,r]*(weight(d,j,k,N)/(adj[d]*adjF[r]))
                        a[r,d,j] += term
                        b[r,d,j] += term*(1-Q(k*(N-j-k+1),(r+1-j)*(N-d)))

            for d in dd:
                more = d+1 in dd
                rows = [[norm[d]]]
                if more:
                    rows[0].append(joint[d])
                    rows.append([joint[d],norm[d+1]])
                    corr[d,j] += joint[d]*(C(d,j)*weight(d+1,j,k,N)/(adj[d]*adj[d+1]))
                for r in rr:
                    row = [cross[d,r]] + ([cross[d+1,r]] if more else [])
                    row += [gramF[r,t] for t in rr if t<r]
                    for col,val in zip(rows,row):
                        col.append(val)
                    rows.append(row+[gramF[r,r]])
                if j==k==0:
                    row = [g[d]] + ([g[d+1]] if more else []) + [mu[r]/SCALE[r] for r in rr]
                    for col,val in zip(rows,row):
                        col.append(val)
                    rows.append(row+[1])
                s.psd(rows)

    inputs(s,h,z,mu)
    for d in range(1,N):
        s.eq(sum(x[d])-g[d], *x[d][d+1:])
        for j in range(min(4,d+1)):
            sx = x[d][j]-mass[d,j]
            if min(d-j,N-d)<=4-j:
                s.eq(sx)
            else:
                s.ge(sx)
        if d+1 < N:
            y = [x[d+1][j]*Q(d+1-j,d+1) for j in range(4)]
            y.append(s.var(positive=True))
            s.ge(max(Q(0),Q(d-3,d+1))*x[d+1][4]-y[4])
            u = s.var(5)
            s.eq(sum(u)-g[d+1], *u[d+1:])
            s.ge(u[0]-x[d+1][0], x[d][0]-u[0],
                 (d+1)*(u[0]-x[d+1][0])-x[d+1][1])
            for j in range(min(4,d+1)):
                sx = x[d][j]-mass[d,j]
                sy = y[j]-mass[d+1,j]*Q(d+1-j,d+1)
                su = u[j]-corr[d,j]
                if min(d-j,N-d)<=4-j:
                    s.eq(su)
                else:
                    s.psd([[sx,su],[su,sy]])
            s.psd([[x[d][4],u[4]],[u[4],y[4]]])

        cost = cost2 = 0
        for r in range(1,min(3,d)+1):
            unit = UNIT[r]*SCALE[r]
            avg = mu[r]/SCALE[r]
            cap = [0,gram(d),triple_cap,quad_cap][r]/SCALE[r]
            s.ge(cap*g[d]-b[r,d,0])
            v = unit*C(d,r)*sum(C(r,j)*b[r,d,j] for j in range(r+1))
            cost += v
            if d+1<N:
                s.ge(cap*(g[d]-g[d+1])-b[r,d,0]+a[r,d+1,0], a[r,d+1,0])
                cost2 += v-unit*C(d,r)*sum(C(r,j)*a[r,d+1,j] for j in range(r+1))
                val = sum(C(r+1,j)*a[r,d+1,j] for j in range(r+1))
                s.psd([[x[d+1][r+1],val],[val,avg/(unit*C(d+1,r+1))]])
        s.ge(g[d]-g[d+1], cost-g[d]+g[d+1])
        if d+1<N:
            s.ge(cost2-g[d]+2*g[d+1]-sum(y))
    s.target = g[N]
    return s


def verify():
    cert = list(map(int,Path(__file__).with_name('slice.txt').read_text('ascii').split()))
    lowers = []
    for h in range(N+1):
        s = system(h)
        lower = check(s,cert)
        print(h,lower*10**9//1)
        lowers.append(lower)
    print('PASS',s.size,len(s.blocks),len(cert)-1,min(lowers)*10**9//1)
    assert min(lowers) >= Q(1,10000)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
