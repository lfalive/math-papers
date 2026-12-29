"""Finite sufficiency over three residue classes. All final tests use rational arithmetic."""
from pathlib import Path
import sys
from functools import cache
from itertools import product
from math import comb as C

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Flag"))
from Check import Linear, Q, root
from Lower import ROWS, cube_root
from Layers import system


def colour(k):
    # Labels 0,1,2 represent pure red, pure blue, mixed.
    return ((1,1),(2,2),(1,2))[k]


@cache
def directions(labels):
    n = len(labels)
    total = 0
    for endpoints in product(*(colour(i) for i in labels)):
        if n == 3:
            for a in range(3):
                b, c = (a+1)%3, (a+2)%3
                total += (2*endpoints[a]-endpoints[b]-endpoints[c])%3 == 0
                total += (2*endpoints[a]+endpoints[b]-sum(colour(labels[a]))-endpoints[c])%3 == 0
        else:
            for a in range(1,4):
                total += (2*endpoints[0]+2*endpoints[a]-sum(endpoints))%3 == 0
    return Q(total,48)


def supports(counts,n):
    size = sum(counts)
    for red in range(n+1):
        for blue in range(n+1-red):
            mix = n-red-blue
            w = Q(C(counts[0],red)*C(counts[1],blue)*C(counts[2],mix),C(size,n))
            if w:yield w,(0,)*red+(1,)*blue+(2,)*mix


@cache
def signs(labels):
    # weight of equal shifts after grouping common sign classes;
    # raw numbers of equal, unequal and opposite shifts for H.
    groups = {}
    for bits in product((0,1),repeat=4):
        x = [colour(t)[b] for t,b in zip(labels,bits)]
        for a in range(1,4):
            if (2*x[0]+2*x[a]-sum(x))%3:continue
            sign = tuple(int(i in (0,a))^u for i,u in enumerate(bits))
            key = tuple(y^sign[0] for y in sign)
            groups.setdefault(key,[]).append((a,sign[0]))
    total=sum(map(len,groups.values()))
    assert 48*directions(labels)==total
    if not total:return 0,0,0,0
    same=sum(len(g)**2 for g in groups.values())
    assert all(len(g)==len(set(g)) and len(g)<=6 for g in groups.values())
    diag = Q(0)
    equal = 0
    for p in range(1,4):
        z=[sum(i==j and (s==t or i==p) for i,s in g for j,t in g) for g in groups.values()]
        equal=max(equal,sum(z))
        diag=max(diag,sum(Q(v,len(g)) for v,g in zip(z,groups.values()))/total)
    opp=0
    for i in range(4):
        def flip(v):
            return tuple(b^(a==i)^(i==0) for a,b in enumerate(v))
        alt=sum(len(g)*len(groups.get(flip(v),[])) for v,g in groups.items())
        assert 50*(same+alt)<=17*total**2
        opp+=alt
    return diag,equal,same,Q(opp,4)


@cache
def quad(labels,K,G,E,D,T,O):
    f = directions(labels)
    if not f:return Q(0),Q(0)
    diag,equal,same,opposite = signs(labels)
    L = diag*D**2+(1-diag)*min(D**2,O+(K*K*G+K*G*G)/10**6)
    H = (equal+opposite)*K*E+(same-equal)*G*T+((48*f)**2-same-opposite)*D*root(K*T)
    assert 0<L<=D**2 and 0<H
    return L*f*f,H/(48**2)


@cache
def inputs(k, counts, pair_only=False):
    n = sum(counts)
    _,m,E,D,T,R,G,t,b,p,g,v,P = ROWS[k]
    E,D,T,R,G = map(Q,(E,D,T,R,G))
    R = Q({16:1113,17:534,18:260}[k],10)
    O = {16:7944,17:1953,18:479}[k]
    pi,gamma,beta = [Q(u,1000) for u in (p,g,v)]
    K = Q(10**6,m)
    loss = max(2*max(0,counts[0]-1,counts[1]-1),counts[0]+counts[1] if counts[2] else 0)
    al = Q(m-loss,m)
    assert 0 < al <= 1 and 2*P >= D**2 and K*E >= G*T
    def off(j):
        if j < 2:return Q(0)
        cut,ex={16:(123,83),17:(110,60),18:(100,34)}[k]
        return min(G*j*(j-1)/K,Q((t*j+b)*(j-1),1000),Q(cut*j*(j-1)+ex,1000))
    def gram(d):
        return (root((gamma+(1-gamma)/d)*((n-1)*beta+off(n-1)))+beta/2+2*pi)/al**2

    means = [Q(0)]*3
    moments = [Q(0)]*4
    # Maxima over all pairs. Slot i indicates a mixed first row, j a mixed second row.
    gmix, bp, bx, by, bz = {
        16:(201,534,547,137,260),
        17:(196,520,522,129,250),
        18:(190,507,507,125,243),
    }[k]
    beta_pair = [[Q(bp,1000),Q(bx,1000)],[Q(by,1000),Q(bz,1000)]]
    @cache
    def pair(i,j,d):
        assert counts[i] and 0 < d <= counts[j]-int(i==j)
        fi = Q(1,2) if i==2 else Q(1)
        fj = Q(1,2) if j==2 else Q(1)
        if i==j==2:
            ell,mixed,mid,tr=n-1,counts[2]-1,1,0
        elif i==j:
            ell,mixed,mid,tr=counts[i]-1,0,1,1
        elif max(i,j)==2:
            ell,mixed,mid,tr=counts[min(i,j)]+counts[2]-1,counts[2]-int(i==2),0,1
        else:
            ell,mixed,mid,tr=counts[2],counts[2],1,0
        def ordinary(h):
            if h<=1:return Q(0)
            ans=off(h)
            if i==2:ans=min(ans,G*m*h*(h-1)/2_000_000)
            return ans
        def xx(h):
            ans=ordinary(h)
            if i!=2 and j==2:
                ans=min(ans,ordinary(counts[i]-1)+ordinary(counts[2]))
            if i==2 and j==2:
                ans=min(ans,G*m*(h*(h-1)-2*counts[0]*counts[1])/2_000_000)
            assert ans>=0
            return ans
        x = (xx(ell)+xx(ell+mid))/2
        old_gamma=Q(gmix,1000) if j==2 else gamma
        bp,bm=beta_pair[i==2]
        norm=(ell-mixed)*bp+mixed*bm+xx(ell)
        val=root((old_gamma+(fj-old_gamma)/d)*norm) if ell else Q(0)
        val=min(val,fi/2+root(fi*fi/4+fj*xx(ell)))
        if i!=j and max(i,j)<2: val=min(val,ell*bm)
        val += mid*(bm if i==2 or i!=j else bp)/2
        return val,tr,fi,fj,x

    if pair_only:
        def score(i,j,d):
            val,tr,*_ = pair(i,j,d)
            return (val+2*pi*tr)/al**2
        return score

    for i,j in product(range(3),repeat=2):
        d = counts[j] - int(i==j)
        if not counts[i] or d<=0:continue
        wi = Q(counts[i]*d,n*(n-1))
        val,tr,fi,fj,x = pair(i,j,d)
        cost=min(val,pair(j,i,counts[i]-int(i==j))[0])
        means[0] += wi*(cost+2*pi*tr)/al**2
        tr_norm = tr*root((4 if i==j else 2)*pi*fi)
        moments[0] += wi*(root(fi*cost+fj*x)+tr_norm)**2/al**3

    J = root(K*P*R)/al**5
    U = (K*R/4+3*Q(cube_root((K*G)**2*P),4)+K*T/24)/al**4
    high = Q(0)
    for w,labels in supports(counts,3):
        if labels[0]==labels[2]!=2:
            means[1] += w*R/al**3
            moments[1] += w*J
            moments[2] += w*U
        else:
            f = directions(labels)
            assert f*T<=R
            means[1] += w*f*T/al**3
            moments[1] += w*f*f*D*root(K*T)/al**5
            moments[2] += w*f*f*K*T/al**4
    for w,labels in supports(counts,4):
        f=directions(labels)
        means[2] += w*f*E/al**4
        L,H=quad(labels,K,G,E,D,T,O)
        moments[3] += w*L/al**6
        if labels[0]==labels[3]!=2:
            H=((2*K*E+7*G*T)/36+3*D*root(K*T)/4)
        high += w*H/al**5
    assert (K*E)**2>=D**2*K*T
    return [*means,*moments,high,*[gram(d) for d in range(1,n)],R/al**3,E/al**4]


def build(k, n, data, profile=None):
    m = ROWS[k][1]
    avg1,avg2,avg3,Z,J,U,L,H,*caps=data
    q,e=caps[-2:]
    def gram(d):
        assert 0<d<n
        return caps[d-1]
    def conditions(s,z,mu):
        z0,z1=z[1]
        s.ge(avg1-mu[1],gram(1)*mu[1]-z0,Z-z0-z1)
        z0,z1,z2=z[2]
        s.ge(avg2-mu[2],q*mu[2]-z0,J-z0-z1,U-z0-2*z1-z2)
        z0,z1,z2,z3=z[3]
        s.ge(avg3-mu[3],e*mu[3]-z0,L-z0-2*z1-z2,H-z0-3*z1-3*z2-z3)
    a=2**(19-k)
    scales = (0,5,35*a,15*a)
    units = (0,Q(4,m),Q(48,10**6),Q(48,10**6))
    assert max(gram(n-1),q/(2*a),e/(2*a))<=20
    assert Z<=5*scales[1]**2 and U<=5*scales[2]**2 and H<=5*scales[3]**2
    enrich = profile_constraints(k,profile,data) if profile else None
    return system(n,scales,units,(1,2*a,2*a),gram,q,e,conditions,enrich)


def profiles(n):
    for a in range(n,-1,-1):
        for b in range(min(a,n-a),-1,-1):
            yield a,b,n-a-b


def profile_constraints(k,p,data):
    assert data==inputs(k,p)
    pair=inputs(k,p,True)
    q,e=data[-2:]
    R=Q({16:1113,17:534,18:260}[k],10)
    T=Q(ROWS[k][4])*q/R

    def cap(r,labels):
        # Averages for supports of a fixed composition in the entire batch.
        if r==1:
            i,j=labels
            return min(pair(i,j,p[j]-int(i==j)),pair(j,i,p[i]-int(i==j)))
        if r==2:
            return q if labels[0]==labels[2]!=2 else directions(labels)*T
        return directions(labels)*e

    @cache
    def bound(sig,i,r):
        # A fixed old set of composition sig, one fixed new label of type i.
        d=sum(sig)
        if r==1:
            return min(data[8+d-1],sum(Q(l,d)*pair(i,j,l) for j,l in enumerate(sig) if l))
        return sum(w*cap(r,tuple(sorted(group+(i,)))) for w,group in supports(sig,r))

    def impose(s,N,g,x,corr,z,mu,a,b,scale):
        assert sum(p)==N
        # Conflict means by support composition.
        for r in (1,2,3):
            total=m2=Linear(0)
            for w,group in supports(p,r+1):
                c=cap(r,group)
                assert 0<=c<=4*scale[r]
                y,t=s.var(),s.var()
                s.ge(y,c/scale[r]-y)
                s.psd([[t,y],[y,1]])
                total+=y*w*scale[r]
                m2+=t*w*scale[r]**2
            s.eq(total-mu[r])
            s.ge(z[r][0]-m2)

        # Success probabilities by composition on the last three layers.
        stats={}
        for d in range(N-3,N):
            for w,flat in supports(p,d):
                sig=tuple(flat.count(i) for i in range(3))
                v=s.var()
                s.ge(v,1-v)
                stats[sig]=w,v
            s.eq(g[d]-sum(w*v for sig,(w,v) in stats.items() if sum(sig)==d))
        for d in range(N-3,N):
            sqv=squ=Linear(0)
            for r in (1,2,3):
                X,Y=Linear(0),Linear(0)
                for sig,(w,v) in stats.items():
                    if sum(sig)!=d:continue
                    if r==1:
                        t=s.var()
                        s.psd([[t,v],[v,1]])
                        sqv+=t*w
                    for i,m in enumerate(p):
                        if m<=sig[i]:continue
                        alpha=w*(m-sig[i])/(N-d)
                        c=bound(sig,i,r)
                        X+=v*(c*alpha/scale[r])
                        if d+1<N:
                            sig2=tuple(h+(j==i) for j,h in enumerate(sig))
                            u=stats[sig2][1]
                            if r==1:
                                s.ge(v-u)
                                t=s.var()
                                s.psd([[t,v-u],[v-u,1]])
                                squ+=t*alpha
                            Y+=u*(c*alpha/scale[r])
                s.ge(X-b[r,d,0])
                if d+1<N:
                    s.ge(X-Y-b[r,d,0]+a[r,d+1,0],Y-a[r,d+1,0])
            s.ge(x[d][0]-sqv)
            if d+1<N:
                s.ge(x[d][0]-2*corr[d,0]+x[d+1][0]-squ)
    return impose
