"""Count the union of both score conditions and the reserve-three criterion."""
import sys
from math import comb
from pathlib import Path
import numpy as np
from MixedScore19 import N, score, count, double_check, LIMIT as OLD
from RankedMixed import LIMIT, THRESHOLDS, SCALE

def ranked(vals,cross=False):
    # Enforce each rank directly after processing its last eligible score.
    t0,t1=int(OLD*SCALE),int(LIMIT*SCALE)
    assert OLD*SCALE==t0 and LIMIT*SCALE==t1 and set(vals)<=set(range(SCALE+1))
    k=17
    bits=comb(len(vals),k).bit_length()
    mask=(1<<((t1+1)*bits))-1
    tab=[1]+[0]*k
    for i,n in enumerate(np.bincount(vals,minlength=SCALE+1)):
        cs=[comb(int(n),j) for j in range(min(k,n)+1)]
        for r in range(k,0,-1):
            tab[r]=(tab[r]+sum((cs[j]*tab[r-j])<<(bits*i*j)
                      for j in range(1,min(r,n)+1) if i*j<=t1))&mask
        if i in THRESHOLDS:
            for j in range(THRESHOLDS.index(i)+1):tab[j]=0
    n=sum((tab[k]>>(bits*j))&((1<<bits)-1) for j in range(t0+1,t1+1))
    if cross:
        # Reverse order. Count the selected rows strictly above each
        # threshold before processing that threshold's bin.
        a=[[0]*(t1+1) for _ in range(k+1)]
        a[0][0]=1
        for i in range(SCALE,-1,-1):
            if i in THRESHOLDS:
                for r in range(k-THRESHOLDS.index(i),k+1):
                    a[r]=[0]*(t1+1)
            size=int((vals==i).sum())
            for r in range(k,0,-1):
                for j in range(1,min(size,r)+1):
                    b=comb(size,j)
                    for u in range(i*j,t1+1):
                        a[r][u]+=b*a[r-j][u-i*j]
        assert n==sum(a[k][t0+1:])
    return n

def verify(path,cross=False):
    s=score(path)
    if cross:double_check(path,s)
    t=np.arange(N,2*N,2)
    prime=np.ones(2*N+1,bool)
    prime[:2]=False
    for i in range(2,1025):
        if prime[i]:prime[i*i::i]=False
    for r in (1,2):
        sel=t%3==r
        denom=comb(int(sel.sum()),17)
        for reserve in (False,True):
            rows=s[sel&~((t>=N+3)&prime[t-3])] if reserve else s[sel]
            prev=comb(len(rows),17)-count(rows,OLD)
            extra=ranked(rows,cross)
            new=prev-extra
            assert 0<new<prev<denom
            target=((723,13),(1302,22))[r-1][int(reserve)]
            assert (target-1)*denom<new*10**9<=target*denom
            print(r,len(rows),'denominator',denom,'old',prev,'extra',extra,'outside',new,
                  'ceil per billion',-(-new*10**9//denom),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify(Path(sys.argv[1]),'--cross-check' in sys.argv)
