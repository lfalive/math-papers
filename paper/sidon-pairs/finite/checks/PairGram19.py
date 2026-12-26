"""Exact pair moments on all nonzero residue targets, before excluding singles.
Uses torch.int8 tensor operands and int32 dot products. See Pad19.md."""
from pathlib import Path
import numpy as np
import torch
from Family19 import prime
import sys,time
from Pad19 import piG
n=1<<19
def one(r,path):
    start=time.perf_counter()
    p=prime()
    target=np.arange(n,2*n,2)
    target=target[target%3==r].copy()
    y=np.flatnonzero(p & (np.arange(len(p))%3==3-r))
    def gpu(a):return torch.as_tensor(a,dtype=torch.int32,device='cuda')
    ys=gpu(y)
    ts=gpu(target)
    pb=torch.as_tensor(p,device='cuda',dtype=torch.int8)
    cols=(len(y)+63)//64*64
    m0=4222
    # Multiplication in blocks, without keeping all the rows on the device.
    def make(i,w):
        t=ts[i:i+w,None]
        h=(len(t)+31)//32*32
        out=torch.zeros((h,cols),dtype=torch.int8,device='cuda')
        v=torch.zeros_like(out)
        for pos in range(0,len(t),192):
            a=t[pos:pos+192]
            j=(a-ys[None,:]).clamp(min=0)
            out[pos:pos+len(a),:len(y)]=pb[j]*((j<n//2)|(ys[None,:]<n//2)).to(torch.int8)
            z=a+ys[None,:]
            x=z//3
            j=(a-x).clamp(min=0)
            v[pos:pos+len(a),:len(y)]=pb[j]*pb[x]*((z%3==0)&((j<n//2)|(x<n//2))).to(torch.int8)
        return out,v
    h=len(target)
    mm=np.load(path/'row19.npy')[(target-n)//2,0].astype(np.int64)
    assert min(mm)>=m0
    sizes=torch.as_tensor(mm,device='cuda')
    def cp(x):return x.cpu().numpy()
    def score(mat,den,factor,ix):
        ratio=(mat.long()*factor+den-1)//den
        a,b=ratio.topk(15,dim=1)
        ix[:]=np.sort(np.hstack((ix,cp(a))),axis=1)[:,::-1][:,:15]
    gamma=np.zeros((h,15),np.int64)
    pi=np.zeros_like(gamma)
    # Store packed arrays in host memory and transfer to the GPU in blocks.
    hpad=(h+31)//32*32
    store=np.empty((2,hpad,cols//8),np.uint8)
    inc=4096
    for i in range(0,h,inc):
        a,b=make(i,inc)
        assert np.array_equal(cp(a[:min(h-i,inc)].sum(1)),mm[i:i+inc])
        for z,v in enumerate([a,b]):
            store[z,i:i+inc]=np.packbits(cp(v),axis=1)
        del a,b,v
    def grab(i):
        return [torch.as_tensor(np.unpackbits(k[i:i+inc],axis=1),dtype=torch.int8,device='cuda')
                for k in store]
    print('inputs',len(y),h,time.perf_counter()-start,flush=True)
    for i in range(0,h,inc):
        a,b=grab(i)
        h1=min(h-i,inc)
        for j in range(0,i+1,inc):
            c,e=(a,b) if j==i else grab(j)
            h2=min(h-j,inc)
            den=sizes[i:i+inc,None]*sizes[None,j:j+inc]
            def cross(l,r):
                return torch._int_mm(l,r.T)[:h1,:h2]
            G=cross(a,c)
            P=cross(a,e)+cross(b,c)
            # Compare a full row of both products to extracted host operands.
            if j==i:
                assert np.array_equal(cp(G.diagonal()),mm[i:i+inc])
                G.fill_diagonal_(0)
                P.fill_diagonal_(0)
            ix=min(h1-1,(i//inc+17*j//inc)%h1)
            if j==0:
                x=np.flatnonzero(np.unpackbits(store[0,i+ix]))
                z=np.flatnonzero(np.unpackbits(store[1,i+ix]))
                xi=np.unpackbits(store[0,j:j+h2],axis=1)
                zi=np.unpackbits(store[1,j:j+h2],axis=1)
                gc=xi[:,x].sum(1)
                pc=xi[:,z].sum(1)+zi[:,x].sum(1)
                if i==j:gc[ix]=pc[ix]=0
                assert np.array_equal(gc,cp(G[ix])) and np.array_equal(pc,cp(P[ix]))
            for mat,fac,tab in ((G,4222000000,gamma),(P,2111000000,pi)):
                score(mat,den,fac,tab[i:i+inc])
                if j!=i:score(mat.T,den.T,fac,tab[j:j+inc])
            del c,e,G,P,den,mat
        del a,b
        if i%(inc*4)==0:
            print(i,round(time.perf_counter()-start,1),gamma.max(),pi.max(),flush=True)
    for name,out in [('gamma',gamma),('pi',pi)]:
        print(name,out.cumsum(1).max(0),flush=True)
    check(target,gamma,pi,r)

def check(target,gamma,pi,r):
    t=np.arange(n,2*n,2)
    assert np.array_equal(target,t[t%3==r])
    assert gamma.shape==pi.shape==(len(target),15)
    assert np.all(gamma[:,1:]<=gamma[:,:-1]) and np.all(gamma>=0)
    assert pi.max()<=28400 and pi.min()>=0
    for d in range(2,17):
        x=piG(d)
        assert int(gamma[:,:d-1].sum(1).max())*x.denominator <= 10**6*(d-1)*x.numerator
    print('PASS',r,len(target),gamma.max(),pi.max())

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for r in (1,2):one(r,Path(sys.argv[1]))
