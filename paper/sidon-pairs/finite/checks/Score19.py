"""Moment scores for band 19. Inputs: SmallRows and Parity19.
Count unordered sets within EACH nonzero residue separately.
"""
from pathlib import Path
import sys
from math import comb
import numpy as np
n=1<<19
scale=64
def weights(path):
    a=np.load(path/'row19.npy')
    b=np.load(path/'moment19.npy')
    p=np.load(path/'parity19.npy')
    assert a.shape==b.shape==(n//2,5) and p.shape==(n//2,2,2)
    assert np.array_equal(a[:,0],b[:,0])
    def cost(u,v,lo,hi):
        return -(-(u-lo*v)*scale//((hi-lo)*v))
    out=np.full(n//2,-1,dtype=np.int32)
    for j,((m,e,g,k,_),(_,w,_,_,_),(h,z)) in enumerate(zip(a.tolist(),b.tolist(),p.sum(1).tolist())):
        if (n+2*j)%3==0:continue
        assert h==m and 4222<=m<20000
        den=512*2*n*m**3
        val=max(0,cost(10**9*e,m**4,7580,9401),
                  cost(10**14*k,m**6,8500,12704),
                  cost(10**8*w+11*den,den,1439,1533),
                  cost(4*10**14*z,m**6,5000,6912))
        assert 0<=val<=scale,(n+2*j,val)
        out[j]=val
    return out

def count(weights,k,limit):
    bins=np.bincount(weights,minlength=scale+1).tolist()
    assert len(bins)==scale+1
    t=int(limit*scale)
    assert t==limit*scale
    m=[[0]*(t+1) for _ in range(k+1)]
    m[0][0]=1
    for j,number in enumerate(bins):
        if not number:continue
        for a in range(k,0,-1):
            for b in range(1,min(number,a)+1):
                u=comb(number,b)
                for x,v in enumerate(m[a-b][:max(0,t+1-b*j)]):
                    if v:m[a][x+b*j]+=u*v
    return sum(m[k])

def check(tab,k,limit):
    t=np.arange(n,2*n,2)
    assert np.array_equal(tab<0,t%3==0)
    # Independent elementary sieve for the reserve criterion.
    pr=np.ones(2*n+1,np.bool_)
    pr[:2]=False
    for d in range(2,1025):
        if pr[d]:pr[d*d::d]=False
    for r in (1,2):
        s=tab[t%3==r]
        total=comb(len(s),k)
        fail=total-count(s,k,limit)
        if k==16:
            assert fail*10**12 <= (43942 if r==1 else 58247)*total
            print('mixed',r,fail,'of',total,'per trillion',-(-fail*10**12//total))
            continue
        assert fail*10**12 <= (11750 if r==1 else 15824)*total
        v=tab[(t%3==r)&~((t>=n+3)&pr[t-3])]
        remain=comb(len(v),k)-count(v,k,limit)
        assert remain*10**12 <= (201 if r==1 else 251)*total
        print('combined',len(v),remain,'of',total,'per trillion',-(-remain*10**12//total))
        print(r,len(s),len(s[s==0]),'exceptions',fail,'of',total,'per trillion',-(-fail*10**12//total))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    tab=weights(Path(sys.argv[1]))
    check(tab,17,7)
    check(tab,16,6.5)
