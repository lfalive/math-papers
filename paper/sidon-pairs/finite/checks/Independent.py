"""Independent spot checks for the GPU row counts, using integer arithmetic only."""
from pathlib import Path
import argparse
import math
import numpy as np

MOD=998244353

def ntt(a,inv):
    n=len(a)
    t=np.arange(n,dtype=np.uint32)
    ix=np.zeros(n,dtype=np.uint32)
    for _ in range(n.bit_length()-1):
        ix=2*ix+(t&1)
        t>>=1
    a=a[ix].astype(np.int64)
    size=1
    while size<n:
        w=pow(3, (MOD-1)//(size*2), MOD)
        if inv: w=pow(w,-1,MOD)
        assert pow(w,size,MOD)==MOD-1
        tbl=np.empty(size,np.int64)
        tbl[0]=1
        k=1
        while k<size:
            tbl[k:k+k]=tbl[:k]*pow(w,k,MOD)%MOD
            k*=2
        m=a.reshape(-1,2*size)
        x=m[:,:size].copy()
        y=(m[:,size:]*tbl)%MOD
        m[:,:size]=np.where(x+y>=MOD,x+y-MOD,x+y)
        m[:,size:]=np.where(x<y,x-y+MOD,x-y)
        size*=2
    return (a*pow(n,-1,MOD))%MOD if inv else a

def primes(n):
    p=np.ones(2*n,dtype=bool)
    p[:2]=False
    for x in range(2,math.isqrt(2*n)+1):
        if p[x]:p[x+x::x]=False
    return p

def verify(n,p):
    k=n.bit_length()-1
    N=1<<k
    M=N if k==20 else N//2
    x=np.arange(2,N//2+1)
    a=x[p[x]&p[n-x]]
    ends=np.r_[a,n-a]
    assert len(set(map(int,ends)))==len(ends) and (ends%2==1).all()
    idx=(ends//2)%M
    v=np.bincount(idx,minlength=M)
    c=ntt(ntt(v,False)**2%MOD,True)
    assert c.sum()==len(ends)**2
    e=int(c@c)
    if k==20:
        m=len(ends);h=int((c*c)@c)
        c[(n//2-1)%M]=0
        return m,e,int(c.max()),h,int(np.maximum(0,7690000*c-134*m*m).sum())
    if k==21:c[(n//2-1)%M]=0
    return len(ends),e,int(c.max())

def main(k,data):
    N=1<<k
    p=primes(N)
    a=np.load(data,mmap_mode='r') if data else None
    if a is not None:assert a.shape==(N//2,5 if k==20 else 3)
    sample={20:[2014238,1050818,1050866,1491928,1782038],21:[2097344,2139866,4162766],22:[4195214,8306834]}[k]+[N,2*N-2,3*N//2,N+198274]
    for n in sample:
        result=verify(n,p)
        print(n,*result,flush=True)
        if a is not None:
            want=tuple(map(int,a[(n-N)//2]))
            if result!=want:raise ArithmeticError((n,want))

if __name__=='__main__':
    opts=argparse.ArgumentParser()
    opts.add_argument('k',type=int,choices=[20,21,22])
    opts.add_argument('data',nargs='?',type=Path)
    args=opts.parse_args()
    main(args.k,args.data)
