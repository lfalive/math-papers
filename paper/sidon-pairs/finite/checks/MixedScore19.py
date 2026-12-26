"""Exact scoring and subset counts. Input arrays come from SmallRows and Parity19."""
from pathlib import Path
from math import comb,isqrt
from fractions import Fraction as F
import sys
import numpy as np
from Mixed17 import LIMIT,TOP,BASE
N=1<<19
SCALE=256

def score(path):
    row=np.load(path/'row19.npy',allow_pickle=False)
    tab=np.load(path/'moment19.npy',allow_pickle=False)
    par=np.load(path/'parity19.npy',allow_pickle=False)
    assert row.shape==tab.shape==(N//2,5) and par.shape==(N//2,2,2)
    assert np.array_equal(row[:,0],tab[:,0])
    assert int(par.max())<2**62
    slopes=[]
    for a,b in zip(BASE,TOP):
        assert a*1000==int(a*1000) and b*1000==int(b*1000)
        slopes.append((int(a*1000),int(b*1000)))
    def cost(i,u,v):
        a,b=slopes[i]
        return -(-(1000*u-a*v)*SCALE//((b-a)*v))
    ans=np.full(N//2,-1,dtype=np.int32)
    lam=(2/F('1.196')+1/F('1.8'))/6000
    for j,((m,e,g,k,_),(_,w,_,_,_),(h,z)) in enumerate(zip(row.tolist(),tab.tolist(),par.sum(1).tolist())):
        if (N+2*j)%3==0:continue
        assert 4222<=m<20000 and m==h and 0<=g<m and m**3<=k
        den=512*2*N*m**3
        # Subtract the cosine loss, rounded DOWN in units of a millionth.
        a=isqrt(10**12*(10**6*(m-g))**3//m**6)
        loss=lam.numerator*a//lam.denominator
        v=w*10**8+11*den
        s=max(0,cost(0,10**6*e,m**4),cost(1,10**12*k,m**6),
              cost(2,10**12*(k-m**3),m**6),cost(3,4*10**12*z,m**6),
              cost(4,v,100*den),cost(5,10000*v-loss*den,10**6*den))
        assert 0<=s<=SCALE
        ans[j]=s
    return ans

def count(vals,limit=LIMIT,k=17):
    # Evaluate the elementary symmetric polynomial at a power of two.
    # Every coefficient is below the radix, even before truncating the answer.
    t=int(limit*SCALE)
    assert t==limit*SCALE and vals.min()>=0 and vals.max()<=SCALE
    b=np.bincount(vals,minlength=SCALE+1).tolist()
    bits=comb(len(vals),k).bit_length()
    assert len(vals)>2*k
    mask=(1<<((t+1)*bits))-1
    # The generating function is a product of (1 + u X^i)^b[i].
    es=[1]+[0]*k
    for i,n in enumerate(b):
        if not n:continue
        c=[comb(n,j) for j in range(min(n,k)+1)]
        for r in range(k,0,-1):
            es[r]=(es[r]+sum((c[j]*es[r-j]) << (bits*i*j)
                             for j in range(1,min(n,r)+1) if i*j<=t))&mask
    return sum((es[-1]>>(bits*j))&((1<<bits)-1) for j in range(t+1))

def double_check(path,s):
    # A direct Fraction calculation and a separate coefficient-by-coefficient DP.
    import Score19
    row=np.load(path/'row19.npy',allow_pickle=False).tolist()
    mom=np.load(path/'moment19.npy',allow_pickle=False).tolist()
    par=np.load(path/'parity19.npy',allow_pickle=False).tolist()
    lam=(2/F('1.196')+1/F('1.8'))/6000
    for i,unit in enumerate(s):
        if unit<0:continue
        m,e,g,k,_=row[i]
        h=par[i][0][1]+par[i][1][1]
        v=F(mom[i][1]*10**6,1024*N*m**3)+F(11,100)
        u=F(10**6*(m-g),m*m)**3
        loss=(lam*isqrt((10**12*u).numerator//(10**12*u).denominator))//1
        args=[F(10**6*e,m**4), F(10**12*k,m**6), F(10**12*(k-m**3),m**6),
              F(4*h*10**12,m**6),v,v-F(loss,10**6)]
        exact=max(0,*(-(-(x-y)*SCALE//(z-y)) for x,y,z in zip(args,BASE,TOP)))
        assert int(unit)==exact
    return Score19

def check(path,verify=False):
    s=score(path)
    if verify:dp=double_check(path,s)
    t=np.arange(N,2*N,2)
    assert np.array_equal(s<0,t%3==0)
    prime=np.ones(2*N+1,bool);prime[:2]=False
    for j in range(2,1025):
        if prime[j]:prime[j*j::j]=False
    for r in (1,2):
        sel=t%3==r
        rows=s[sel]
        remaining=s[sel&~((t>=N+3)&prime[t-3])]
        den=comb(len(rows),17)
        fail=den-count(rows)
        joint=comb(len(remaining),17)-count(remaining)
        if verify:
            original=dp.scale
            try:
                dp.scale=SCALE
                for a in (rows,remaining):assert count(a)==dp.count(a,17,LIMIT)
            finally:dp.scale=original
        assert 0<=joint<=fail<=den
        assert fail*10**9 <= (53976 if r==1 else 91262)*den
        assert joint*10**9 <= (884 if r==1 else 1478)*den
        print(r,len(rows),len(remaining),'denominator',den,'outside',fail,'combined outside',joint)
        print('ceil per billion',-(-fail*10**9//den),-(-joint*10**9//den),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    check(Path(sys.argv[1]),'--cross-check' in sys.argv)
