"""Standalone exact verifier for q=4. No solver required. Run without -O."""
import itertools as it
from math import comb,prod
from fractions import Fraction
from pathlib import Path
import json
assert __debug__
if not __debug__: raise ValueError('Use normal Python')
def B(n,k):return comb(n,k) if n>=k>=0 else 0

def uniform(n,a,m,q):
    N=n-a
    T=m*(q+a)
    if n+a<2*T:return True
    for k in range(N+1):
        fails=0
        for j in range(N):
            d=min(N-1,3+j//m)
            fails+=B(N-1-d,k)+d*B(N-1-d,k-1)
        if fails < (T-a-k)*B(N,k):return True
    return False

def masks(n,ds):
    # all possible multisets of nonempty intersections with the roots
    R=len(ds)
    for E in it.product((0,1),repeat=R*(R-1)//2):
        rt=[0]*R
        for e,(x,y) in zip(E,it.combinations(range(R),2)):
            rt[x]+=e<<y;rt[y]+=e<<x
        deg=[d-t.bit_count() for d,t in zip(ds,rt)]
        if min(deg)<0:continue
        keys=[x for x in range(1<<R) if x.bit_count()>=2]
        for A in it.product(*(range(1+min(z for i,z in enumerate(deg) if x>>i&1)) for x in keys)):
            nn=[0]*(1<<R)
            for x,num in zip(keys,A):nn[x]=num
            for i,t in enumerate(deg):
                nn[1<<i]=t-sum(nn[x] for x in keys if x>>i&1)
            nn[0]=n-R-sum(nn)
            if min(nn)>=0:yield tuple(rt),tuple(nn)
def sym(rt,nn,ds):
    for perm in it.permutations(range(len(rt))):
        if [ds[j] for j in perm]!=list(ds):continue
        def ren(x):return sum(((x>>j)&1)<<i for i,j in enumerate(perm))
        vv=[0]*len(nn)
        for i,z in enumerate(nn):vv[ren(i)]=z
        yield tuple(ren(rt[i]) for i in perm),tuple(vv)

def verify(n,a,m,q,ds,rt,nn,obj):
    def integers(x):
        return type(x) is int or (type(x) is list and all(integers(t) for t in x))
    assert integers(obj)
    data,pr,yy=obj
    live=[i for i,s in enumerate(nn) if s]
    T=m*(q+a)
    assert len(pr)==n-1 and min(pr)>=0
    budget=-sum((m-ds.count(i))*x for i,x in enumerate(pr,1))
    prices=iter(yy)
    low=next(prices) if a else 0
    budget-=low*a
    gp={}; link={}
    for i in live:
        gp[i]=next(prices)
        budget-=gp[i]*nn[i]
        link[i,i]=0
        for j in live:
            if j<i:
                link[i,j]=next(prices);link[j,i]=-link[i,j]
    assert not list(prices)
    for w,t,h in data:
        assert w>0 and 0<=t<2**len(rt)
        assert len(h)==len(nn) and all(0<=k<=s for k,s in zip(h,nn))
        for j,r in enumerate(rt):
            assert t>>j&1 or (r&t).bit_count()+sum(x for i,x in enumerate(h) if i>>j&1)>=2
        budget+=w*(T-t.bit_count()-sum(h))
    assert budget>0
    tally=0
    for i in live:
        lim=[nn[j]-(i==j) for j in live]
        schedules=[]
        for w,t,h in data:
            fixed=(i&t).bit_count()
            if fixed>=2:continue
            den=prod(comb(nn[j],h[j]) for j in live)
            lookup=[[(B(L-z,h[j]),z*B(L-z,h[j]-1)) for z in range(L+1)] for L,j in zip(lim,live)]
            schedules.append((w,fixed,den,lookup))
        for v in it.product(*(range(L+1) for L in lim)):
            d=i.bit_count()+sum(v)
            if d<1 or (d<=2 and a==0) or ds.count(d)==m:continue
            bound=gp[i]+pr[d-1]+low*(d<=2)+sum(z*link[i,j] for z,j in zip(v,live))
            value=0
            for w,fixed,den,lookup in schedules:
                x,y=1,0
                for row,z in zip(lookup,v):
                    b,c=row[z]
                    x,y=x*b,y*b+x*c
                num=x+(y if fixed==0 else 0)
                value+=(w*num+den-1)//den
            assert value<=bound,(n,i,v,value,bound)
            tally+=1
    return tally,Fraction(budget,sum(x[0] for x in data))

def check(m,params,file):
    records={}
    for line in Path(__file__).with_name(file).read_text().splitlines():
        n,rt,nn,cert=json.loads(line)
        records[n,tuple(rt),tuple(nn)]=cert
    for n,a,ds in params:
        assert n<=4*(2*m+a)
        need=set(masks(n,ds))
        count=0;total=0;worst=1
        for nn0,rt,nn in list(records):
            if nn0!=n:continue
            assert (rt,nn) in need
            need.difference_update(sym(rt,nn,ds))
            t,gap=verify(n,a,m,4,ds,rt,nn,records.pop((n,rt,nn)))
            count+=1;total+=t;worst=min(worst,gap)
        assert not need
        print('n',n,'profiles',count,'row types',total,'minimum margin',worst,flush=True)
    assert not records
if __name__=='__main__':
    for a in range(5):
        for n in range(max(3,a+1),15+4*a):
            assert uniform(n,a,2,4),(a,n)
    params=[(n,a,(3,3) if n in (15,16,19,20,23,27) else (3,3,4)) for a in range(5) for n in (15+4*a,16+4*a)]
    check(2,params,'Samples.jsonl')

    check(3,[(24,0,(3,3,3))],'Triples.jsonl')
