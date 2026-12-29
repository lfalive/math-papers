"""Exact VxV and VxP capacities by classes. Integer GPU products, no input arrays."""
import sys
import math
import time
import numpy as np
import torch

def verify(k):
    n = 1 << k
    m = {16:714,17:1278,18:2328}[k]
    h = n//2
    prime = np.ones(2*n, np.bool_)
    prime[:2] = False
    for f in range(2,math.isqrt(2*n)+1):
        if prime[f]:
            prime[f*f::f] = False
    prime[2:4]=False
    p = np.flatnonzero(prime).astype(np.int32)
    labels = np.arange(n,2*n,2,dtype=np.int32)
    sizes = np.zeros(h,dtype=np.int64)
    width = ((len(p)+63)//64)*64
    bits = np.zeros((2,h,width//8),np.uint8)
    for start in range(0,h,128):
        r = labels[start:start+128,None] - p[None,:]
        incl = prime[np.maximum(0,r)]
        V = incl & ((r<n//2)|(p<n//2))
        sizes[start:start+128]=V.sum(axis=1)
        for a,A in enumerate((V,incl)):
            w=np.packbits(A,axis=1)
            bits[a,start:start+128,:w.shape[1]]=w
    assert sizes.min()>=m and sizes.max()<=20000
    assert sizes[labels%3==0].min()>=2*m
    inc=4096
    def chunk(i):
        return [torch.as_tensor(np.unpackbits(row[i:i+inc],axis=1),device='cuda',dtype=torch.int8)
                for row in bits]
    mm=torch.as_tensor(sizes,device='cuda')
    peak=torch.zeros((2,3,h),device='cuda',dtype=torch.int64)
    def apply(q,a,den,i,j):
        val=(a.long()*(m*10**6)+den-1)//den
        for c in range(3):
            off=(c-j)%3
            cur=peak[q,c,i:i+inc]
            torch.maximum(cur,val[:,off::3].amax(dim=1),out=cur)
    t0=time.perf_counter()
    for i in range(0,h,inc):
        a,b=chunk(i)
        x=mm[i:i+inc,None]
        for j in range(0,i+1,inc):
            u,v=(a,b) if i==j else chunk(j)
            y=mm[None,j:j+inc]
            both=torch._int_mm(a,u.T)
            first=torch._int_mm(a,v.T)
            other=first.T if i==j else torch._int_mm(b,u.T)
            if i==j:
                assert np.array_equal(both.diagonal().cpu().numpy(),sizes[i:i+inc])
                assert torch.equal(both.diagonal(),first.diagonal())
                both.fill_diagonal_(0)
                first.fill_diagonal_(0)
            if j==0:
                r=(i//inc+5)%inc
                for mat,l,z in ((both,a,u),(first,a,v),(other,b,u)):
                    ids=np.flatnonzero(l[r].cpu().numpy())
                    count=z.cpu().numpy()[:,ids].sum(1)
                    if i==j:count[r]=0
                    assert np.array_equal(count,mat[r].cpu().numpy())
            apply(0,both,x*y,i,j)
            apply(1,first,x*x,i,j)
            if i!=j:
                apply(0,both.T,x.T*y.T,j,i)
                apply(1,other.T,y.T*y.T,j,i)
            del both,first,other,u,v
        del a,b
        if i%16384==0:
            torch.cuda.synchronize()
            print(k,i,h,round(time.perf_counter()-t0,2),flush=True)
    values=peak.cpu().numpy()
    for slot in range(2):
        for imix in (False,True):
            for jmix in (False,True):
                cap=max(int(values[slot,c,(labels%3==0)==imix].max()) for c in range(3)
                        if ((n+2*c)%3==0)==jmix)
                if slot==0 and imix and jmix:
                    assert cap<={16:201,17:196,18:190}[k]*1000
                if slot==1:
                    assert cap<={16:(534,547,137,260),17:(520,522,129,250),
                                18:(507,507,125,243)}[k][2*imix+jmix]*1000
                print('CAP',k,slot,int(imix),int(jmix),cap,flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    for k in (16,17,18):
        try:
            verify(k)
        finally:
            torch.cuda.empty_cache()
