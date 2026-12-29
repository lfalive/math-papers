"""The deletion system of Flag/Deletion.py with an optional callback.
The callback adds only the profile constraints from Residues.py.
"""
from math import comb as C
from pathlib import Path
from Check import Linear, Program, Q, check, root
from Slice import weight, normalize


def system(N, SCALE, UNIT, mean_scales, gram, triple_cap, quad_cap, inputs, enrich=None):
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
    if enrich is not None:
        enrich(s, N, g, x, corr, z, mu, a, b, SCALE)
    s.target = g[N]
    return s
