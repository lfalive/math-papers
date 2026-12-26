"""Continuous upper bounds for band 19, keeping the two endpoint residues.
All coefficients use Python integers and fractions. See Palette.md.
"""
import itertools as it
from functools import lru_cache as cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from Progress20 import F, P, root, up, step, a_limit
from SmallBound import sqrt, params, last_three
from SmallInputs import config, offdiag

# Order: both endpoints 1, both 2, or one of each.
colors=((1,1),(2,2),(1,2))
targets=(2,1,0)
m,E,D,T,R,pi,_=config(19)
K=F(10**6,m)
J=F('914.3')
H=1250
def div(a,b):
    return -(-a//b)

@cache(None)
def forms(types):
    size=len(types)
    f=[0]*size
    signs=[[] for _ in range(8)]
    for bits in it.product((0,1),repeat=size):
        x=[colors[t][i] for t,i in zip(types,bits)]
        if size==3:
            for j in range(3):
                y,z=x[(j+1)%3],x[(j+2)%3]
                f[j]+=int((2*x[j]-y-z)%3==0)
                f[j]+=int((2*x[j]+y-z-targets[types[j]])%3==0)
        else:
            for j in range(1,4):
                if (2*(x[0]+x[j])-sum(x))%3:continue
                f[j]+=1
                e=[int(t in (0,j))^bits[t] for t in range(3)]
                last=int(3 in (0,j))^bits[3]
                key=4*(e[0]^last)+2*(e[1]^last)+(e[2]^last)
                signs[key].append((j,last))
    n=sum(f)
    if size==3:
        r=3*min(f)
        return n,r*R+(n-r)*T
    assert sum(map(len,signs))==n
    same=sum(len(v)**2 for v in signs)
    opposite=sum(len(v)*len(signs[j^7]) for j,v in enumerate(signs))
    assert 50*(same+opposite)<=17*n*n
    if types[-1]==2 and 1 not in types:
        # A partition may have zero shift; at most one does.
        for part in range(1,4):
            equal=sum(j==k and (e==d or j==part)
                      for v in signs for j,e in v for k,d in v)
            h=((opposite+equal)*K*E+(same-equal)*config(19)[-1]*T
               +(n*n-same-opposite)*D*sqrt(K*T))
            assert h<=1000*n*n
    return n,0

@cache(None)
def contacts(old,i,r):
    rows=tuple(t for t,c in enumerate(old) for _ in range(c))
    counts=[{} for _ in range(r)]
    n=total=0
    for a in it.combinations(range(len(rows)),r):
        weight,q=forms(tuple(rows[j] for j in a)+(i,))
        n+=weight
        total+=q
        for k,b in enumerate(counts,1):
            for h in it.combinations(a,k):b[h]=b.get(h,0)+weight
    # h[0] indexes an initial row iff the subset touches the initial group.
    all_max=[max(g.values(),default=0) for g in counts]
    initial=[max((t for h,t in g.items() if h[0]<old[0]),default=0) for g in counts]
    return n,total,all_max,initial

@cache(None)
def pair_coeff(total,i,j):
    a=b=c=0
    for x,y in it.product(colors[i],colors[j]):
        f=(x+y)%3
        k=total[targets.index(f)]-int(targets[j]==f)
        assert k>=0
        mid=(2*f-targets[i]-targets[j])%3==0
        if k or mid:
            g=offdiag(19,k) if k else 0
            if mid:g=(g+offdiag(19,k+1))/2
            a+=F(1,2)
            b+=sqrt(F(1,4)+g)
        c+=int((targets[i]+y)%3==0)+int((targets[j]+x)%3==0)
    return a+c*pi,b,c

@cache(None)
def planes(n,H,quad_D=D):
    result=[]
    for j in range(76):
        y=F(11,10)**j/1000
        z=3*quad_D*quad_D+y*H
        result.append((up(n*n*z/(3+y))*P,up(n*z/(2+y)),up(n*z/(1+y)),up(n*z/y)))
    return result

def extend(total,old,i,w,base=None,*,quad_D=D,resolution=None):
    v=up(1/w-1)
    s=(2*(total[i]-1) if i<2 else total[0]+total[1])
    aa=bb=cc=bmax=0
    for typ,t in enumerate(old):
        if t:
            x,y,z=pair_coeff(total,i,typ)
            aa+=x*t
            bb+=y*t
            cc+=z*z*t
            bmax=max(bmax,y)
    t0,t1,t2=up(bb),up(bmax),up(cc*pi*(1-pi))
    h0=up(s+aa)
    def low(a):return div(10**6*(h0+root(t0*(t0+div(t1*a,P)))+root(t2*a)),m)

    n,avg,f,fi=contacts(old,i,2)
    if n:
        q=avg/n
        j0=up(J)
        vv=up(K*q-q*q)
        assert 0<j0<vv and f[0]>=f[1] and K>2*q
    constant=up(avg)
    h,_,l,li=contacts(old,i,3)
    quad=planes(h,1000 if i==2 and old[1]==0 else H,quad_D) if h else []
    if base is None:
        # Whole simplex at once, using a+b+c <= v.
        tr=constant+root(n*v*(f[0]*j0+f[1]*(vv-j0))) if n else 0
        qu=root(min(t+v*max(a*l[0],b*l[1],c*l[2]) for t,a,b,c in quad)) if h else 0
        return low(v)+tr+qu
    g0,prev=base
    cap=up(g0/w-1)
    assert 0<=cap<=v
    lim=a_limit(sum(old),w,prev/w-1)
    def clip(value,weight,touch):
        return min(value*weight,value*touch+(weight-touch)*cap)
    best=0
    width=resolution or (160 if total==(14,0,5) else 24)
    for ia in range(width):
        a=div(lim*(ia+1),width)
        rest=v-lim*ia//width
        if rest<0:continue
        cost=low(a)
        x=clip(a,f[0],fi[0])
        e=clip(a,l[0],li[0])
        for ib in range(width):
            b=div(rest*(ib+1),width)
            c=rest-rest*ib//width
            y=clip(b,f[1],fi[1])
            tr=constant+(root(n*(x+y)*vv) if x*vv<=(x+y)*j0
                         else root(n*x*j0)+root(n*y*(vv-j0)))
            z=clip(b,l[1],li[1])
            u=clip(c,l[2],li[2])
            qu=root(min(t+g*e+j*z+r*u for t,g,j,r in quad)) if h else 0
            best=max(best,cost+tr+qu)
    return best

@cache(None)
def initial(n):
    data=list(params(19,n))
    data[6]=F('.1463')
    beta,gamma=F('.485'),F('.378')
    w=[F(1)]
    for d in range(n):
        cap=None
        if d:
            norm=gamma+(1-gamma)/d
            cap=sqrt(norm*((n-1)*beta+offdiag(19,n-1)))+beta/2
        cost,_=step(w,d,30000,data,cap)
        w.append(F(w[-1]*(P-cost)//1,P))
    return w[-1],w[-2]

def certify(total):
    a,b,c=total
    if (a,b,c)==(16,2,1):
        # Use Tail19.py for the two deterministic row bounds.
        base=initial(16)
        bill=extend(total,(16,0,0),2,base[0],base)
        live=1-F(bill,10**6*P)-F(238,m)
        z=F('.365')
        rate=1-4*(33/(m*z)+F('.02638')/z**2)-43/(m*z**2)
        assert live>0 and rate>0
        return base[0]*live*z**2*rate
    if (a,b,c)==(16,3,0):
        assert initial(a)[0]>0 and last_three()>0
        return initial(a)[0]*(1-F(996,m))**3*last_three()
    if a>=12:
        old=[a,0,0]
        base=initial(a)
        w=base[0]
        order=[2]*c+[1]*b
    else:
        old=[0,0,0]
        w=F(1)
        base=None
        order=[0]*a+[1]*b+[2]*c
    for i in order:
        bill=extend(total,tuple(old),i,w,base)
        ratio=1-F(bill,10**6*P)
        w=F(w*ratio*P//1,P)
        if w<=0:return F(0)
        old[i]+=1
    return w

def main():
    assert (J/6)**3>=(K*D**2/16)**2 and H>=(17*K*E+33*D*sqrt(K*T))/50
    total=0
    for a in range(17):
        passed=[]
        for b in range(max(0,a-14),min(a,19-a)+1):
            p=a,b,19-a-b
            y=certify(p)
            assert y>0,p
            if a-b==14: print('sharp',p,int(P*y))
            passed.append(int(P*y))
        print(a,len(passed),min(passed))
        total+=len(passed)
    print('PASS',total,'unordered profiles')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    main()
