"""Independent integer checks using the original prime values."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from Family19 import prime
from JointRows import MASS,LENGTH
from Upper import JOINT
from Joint19 import C,B

# Published rounded maxima for the four finite intervals (Joint.md).
MAXIMA={(16,512):(1563,3096),(17,1024):(1751,3843),
        (18,1024):(1922,4539),(19,1024):(2411,7016)}

import numpy as np
from scipy.sparse import csr_matrix
def inspect(path,h,r,k0):
    N=1<<k0
    gap=6 if k0==19 else 2
    length=LENGTH[k0]
    a=np.load(path/f'joint{k0}_{r}_{h}.npz')
    t,m,raw=(a[k] for k in ('t','m','raw'))
    goals=np.arange(2*N-gap*h,2*N,2)
    assert np.array_equal(t,goals[goals%3==r] if gap==6 else goals)
    assert np.array_equal(2*m,np.load(path/f'row{k0}.npy')[(t-N)//2,0])
    assert raw.shape==(2,h,h) and raw.min()>=0 and raw.max()<10**7
    pr=prime()
    xx=np.flatnonzero(pr[:N//2])
    def selected(i):
        y=xx[pr[t[i]-xx]]
        assert len(y)==m[i]
        return y
    def verify(i,j):
        u,v=t[i],t[j]
        x,y=selected(i),selected(j)
        L=np.zeros(2*N,np.int32);L[x]=1
        z=L[y+t[:,None]-v]+L[y+u-t[:,None]]
        z[j]=0
        z[i]=L[y]+L[y+u-v]
        if (u-v)%4==0:z[i]+=L[y+(u-v)//2]
        seen=set()
        for k,s in enumerate(t):
            if k==i or k==j:continue
            key=tuple(sorted([s-v,u-s]))
            if key in seen or key[0]==key[1]:z[k]=0
            seen.add(key)
        a=csr_matrix(z)
        c=(a@a.T).toarray()
        diag=np.diag(c).copy()
        one=z.sum(1)
        q1=one[i];one[i]=0
        q1+=sum(sorted(one)[2-length:])
        two=diag+2*c[:,i]
        c[:,i]=0
        np.fill_diagonal(c,0)
        two+=np.sort(c)[:,3-length:].sum(1).astype(np.int32)
        two[i]=0
        q2=int(diag[i])+sum(sorted(two)[2-length:])
        assert np.array_equal([q1,q2],raw[:,i,j]),(i,j,q1,q2,raw[:,i,j])
    for i,j in [(0,h-3),(h//4,h//4+2),(h-1,h//3),(h-1,1),(3,4),(h//2,h//2+1)]:verify(i,j)
    for k,den in enumerate((4*m[:,None]*m[None,:],16*m[:,None]**2*m[None,:])):
        v=(raw[k]*MASS[k0]**(k+1)*1000+den-1)//den
        assert np.array_equal(v,a[['first','second'][k]])
        if (k0,h) in MAXIMA:
            budget=(C*1000,B*1000) if k0==19 else JOINT[k0]
            assert int(v.max())<=MAXIMA[k0,h][k]<=budget[k],(k0,h,r,k,v.max())
        i,j=np.unravel_index(v.argmax(),v.shape)
        verify(i,j)
        cost=np.sort(v)[:,-18:][:,::-1].cumsum(1).max(0)
        print(k0,h,r,k,t[i],t[j],((cost+np.arange(18))//np.arange(1,19)).tolist(),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for k0 in map(int,sys.argv[3:]):
        for r in ((1,2) if k0==19 else (0,)):
            inspect(Path(sys.argv[1]),int(sys.argv[2]),r,k0)
