"""Arbitrary twelve or fifteen targets in bands 17 or 18.
Verify with standard Python and assertions on. See Deletion.md.
"""
from math import comb as C
from pathlib import Path
from Check import Linear, Program, Q, check, root
from Slice import weight, normalize
from Lower import ROWS, cube_root


def system(N, SCALE, UNIT, mean_scales, gram, triple_cap, quad_cap, inputs):
    # Full endpoint and label degrees, adjacent Gram blocks.
    assert N >= 9
    s = Program()
    g = s.var(N+1,True)
    x = {d:s.var(5,True) for d in range(1,N)}
    mu = [None] + [a*w for a,w in zip(s.var(3),mean_scales)]
    s.eq(g[0]-1, g[1]-1)
    z = {r:[0]*(r+1) for r in range(1,4)}
    a,b = {},{}
    mass,corr = {},{}
    # d times the success product for two d-sets sharing d-1 labels.
    neighbor = {d:Linear(0) for d in range(1,N)}

    over = {(r,d):Linear(0) for r in range(1,4) for d in range(max(r-1,1),N-1)}
    for j in range(N):
        for d in range(max(1,j),N):
            mass[d,j] = corr[d,j] = Linear(0)
        for r in range(max(1,j),4):
            for d in range(r,N):
                a[r,d,j] = b[r,d,j] = Linear(0)

        for k in range((N-j)//2+1):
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
                neighbor[d] += norm[d]*(w/adj[d]**2)*(d-j-Q(k*(N-j-k+1),N-d))
                if d+1 in dd:
                    joint[d] = s.var()
                for r in rr:
                    cross[d,r] = s.var()
                    if j<r and d+1>=r and d+1<N:
                        # Two labels outside the old set. See Deletion.md.
                        B = 1-Q(k*(N-j-k+1),(r+1-j)*(N-d))
                        B1 = 1-Q(k*(N-j-k+1),(r+1-j)*(N-d-1))
                        rho = 1-Q(k*(N-j-k+1),(1+d-j)*(N-d))
                        B2 = B + (rho*B1-B)*Q(d+1-j,r-j)
                        over[r,d] += cross[d,r]*(weight(d,j,k,N)/(adj[d]*adjF[r]))*(C(r-1,j)*B2)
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

    inputs(s,z,mu)
    for (r,d),val in over.items():
        b1 = sum(C(r,j)*b[r,d+1,j] for j in range(r+1))
        s.ge(val-b1)
    for d in range(1,N):
        s.eq(sum(x[d])-g[d], *x[d][d+1:])
        for j in range(min(4,d+1)):
            s.eq(x[d][j]-mass[d,j])
        if d>=4:s.eq(x[d][4]-sum(mass[d,j] for j in range(4,d+1)))
        if d+1 < N:
            e=d+1
            y=[mass[e,j]*Q(e-j,e) for j in range(e)]
            u0=corr[d,0]
            s.eq(sum(corr[d,j] for j in range(d+1))-g[e])
            s.ge(u0-x[e][0],x[d][0]-u0,e*(u0-x[e][0])-x[e][1])
        weighted = 0
        cost = cost2 = 0
        for r in range(1,min(3,d)+1):
            unit = UNIT[r]*SCALE[r]
            avg = mu[r]/SCALE[r]
            cap = [0,gram(d),triple_cap,quad_cap][r]/SCALE[r]
            s.ge(cap*g[d]-b[r,d,0])
            v = unit*C(d,r)*sum(C(r,j)*b[r,d,j] for j in range(r+1))
            cost += v
            weighted += r*v
            if d+1<N:
                s.ge(cap*(g[d]-g[d+1])-b[r,d,0]+a[r,d+1,0], a[r,d+1,0])
                cost2 += v-unit*C(d,r)*sum(C(r,j)*a[r,d+1,j] for j in range(r+1))
                val = sum(C(r+1,j)*a[r,d+1,j] for j in range(r+1))
                s.psd([[x[d+1][r+1],val],[val,avg/(unit*C(d+1,r+1))]])
        # Count the common deletions of active supports.
        layer = neighbor[d]-d*g[d+1]
        slip = cost-g[d]+g[d+1]
        s.ge(g[d]-g[d+1],slip,weighted-layer-slip,layer-weighted+6*slip)
        if d+1<N:
            s.ge(cost2-g[d]+2*g[d+1]-sum(y))
    s.target = g[N]
    return s




def deletion_system(k):
    n,m,E,D,T,R,G,t,b,p,g,v,P = ROWS[k]
    E,D,T,R,G = map(Q,(E,D,T,R,G))
    n += 1
    # Threshold and total excess in thousandths on the prime support.
    if k==17:
        cut,extra = 110,60
        R = Q('53.4')
    else:
        assert k==18
        cut,extra = 100,34
    pi,gamma,beta = [Q(u,1000) for u in (p,g,v)]
    K = Q(10**6,m)
    al = Q(m-2*(n-1),m)
    assert 0<al<=1 and 2*P>=D**2 and K*E>=G*T
    def off(j):
        return Q(cut*j*(j-1)+extra,1000)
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
    # The implementation stores the means as mu[1], mu[2]/(2a), mu[3]/(2a).
    assert max(gram(n-1),q/(2*a),e/(2*a)) <= 20
    assert Z <= 5*scales[1]**2 and U <= 5*scales[2]**2 and H <= 5*scales[3]**2
    return system(n,scales,units,(1,2*a,2*a),gram,q,e,moments)


def verify():
    for k in (17,18):
        s = deletion_system(k)
        src = Path(__file__).with_name(f'delete{k}.txt')
        cert = list(map(int,src.read_text('ascii').split()))
        bound = check(s,cert)
        print(k,ROWS[k][0]+1,s.size,len(s.blocks),len(cert)-1,bound*10**9//1)
        assert bound >= Q(1,10000)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
