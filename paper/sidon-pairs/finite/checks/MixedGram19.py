"""All cross products for the 3y-j=x term with incoming mixed row."""
from pathlib import Path
import numpy as np
import torch
from Family19 import prime
import sys,time
n=1<<19
def one(r,path):
    pr=prime()
    targets=np.arange(n,2*n,2)
    a=targets[targets%3==r]
    c=targets[targets%3==0]
    m=np.load(path/'row19.npy')[:,0].astype(np.int64)
    ma,mc=m[(a-n)//2],m[(c-n)//2]//2
    assert min(ma)>=4222 and min(mc)>=4222
    y=np.flatnonzero(pr & (np.arange(len(pr))%3==3-r))
    cols=(len(y)+63)//64*64
    inc=4096
    start=time.perf_counter()
    def gpu(x,dtype):return torch.as_tensor(x,dtype=dtype,device='cuda')
    ys=gpu(y,torch.int32)
    pb=gpu(pr,torch.int8)
    def make(t,red):
        out=torch.zeros(((len(t)+31)//32*32,cols),dtype=torch.int8,device='cuda')
        for i in range(0,len(t),128):
            u=gpu(t[i:i+128,None],torch.int32)
            z=u+ys[None,:]
            x=z//3 if red else ys[None,:]
            j=(u-x).clamp(min=0)
            hit=pb[j]*pb[x]*((j<n//2)|(x<n//2)).to(torch.int8)
            if red:hit=hit*(z%3==0).to(torch.int8)
            out[i:i+len(u),:len(y)]=hit
        return out
    half=[]
    for j in range(0,len(c),inc):
        b=make(c[j:j+inc],False)
        assert np.array_equal(b.sum(1).cpu().numpy()[:len(c)-j],mc[j:j+inc])
        half.append(np.packbits(b.cpu().numpy(),axis=1))
    highest=0
    M=gpu(mc,torch.int64)
    for i in range(0,len(a),inc):
        lo=a[i:i+inc]
        v=make(lo,True)
        mm=gpu(ma[i:i+inc,None],torch.int64)
        for k,tmp in enumerate(half):
            j=k*inc
            h=np.unpackbits(tmp,axis=1)
            w=gpu(h,torch.int8)
            q=torch._int_mm(v,w.T)[:len(lo),:len(c)-j]
            if k==(i//inc)%len(half):
                # Independently reconstruct a sample row in original units.
                t=lo[len(lo)//2]
                x=np.flatnonzero(pr[:n//2]&pr[t:t-n//2:-1])
                z=3*np.r_[x,t-x]-t
                f=np.flatnonzero(np.isin(y,z))
                assert np.array_equal(f,np.flatnonzero(v[len(lo)//2].cpu().numpy()))
                assert np.array_equal(h[:len(c)-j,f].sum(axis=1),q[len(lo)//2].cpu().numpy())
            den=mm*M[None,j:j+inc]
            highest=max(highest,int(((4222000000*q.long()+den-1)//den).max()))
        if i%(inc*4)==0: print(r,i,highest,round(time.perf_counter()-start,1),flush=True)
    print('final',r,highest,flush=True)
    assert highest<=36100

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for r in (1,2):one(r,Path(sys.argv[1]))
