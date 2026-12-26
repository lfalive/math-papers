"""Exact restricted Gram products for a family of band-19 targets.
Usage: python -B Family19.py 35 1 1 output.npz
The interval starts at (numerator/denominator)*2^19.
"""
from pathlib import Path
import time,sys
import numpy as np
import torch
N=1<<19

def prime():
    p=np.ones(2*N+1,np.bool_)
    p[:2]=False
    for i in range(2,1025):
        if p[i]:p[i*i::i]=False
    p[:4]=False
    return p

def matrices(p,res,step,low):
    t=np.arange(2*step,2*N,2*step,dtype=np.int64)
    t=t[(t%3==res)&(t>=low)]
    assert len(t)>0 and t.min()>=N
    y=np.flatnonzero(p & (np.arange(len(p))%3==3-res))
    w=(len(y)+63)//64*64
    h=(len(t)+31)//32*32
    ys=torch.as_tensor(y,device='cuda',dtype=torch.int32)
    ts=torch.as_tensor(t,device='cuda',dtype=torch.int32)
    idx=(ts[:,None]-ys[None,:]).clamp(min=0)
    pb=torch.as_tensor(p,device='cuda',dtype=torch.int8)
    def table():
        return torch.zeros((h,w),dtype=torch.int8,device='cuda')
    u=table()
    u[:len(t),:len(y)]=pb[idx]*((idx<N//2)|(ys[None,:]<N//2)).to(torch.int8)
    v=table()
    # At position 3x-i mark whether x belongs to V_i.
    for j in range(len(t)):
        bits=pb.clone()
        bits.zero_()
        bits[ys]=u[j,:len(y)]
        z=ys+ts[j]
        v[j,:len(y)]=bits[z//3]*(z%3==0).to(torch.int8)
    def gram(a,b):
        return torch._int_mm(a,b.T)[:len(t),:len(t)].cpu().numpy().astype(np.int64)
    common=gram(u,u)
    q=gram(v,u)
    sizes=common.diagonal().copy()
    assert np.all(sizes>=4000) and np.all(sizes<20000)
    np.fill_diagonal(common,0);np.fill_diagonal(q,0)
    den=sizes[:,None]*sizes[None,:]
    norm=int(sizes.min())
    def up(x,y):return (x+y-1)//y
    γ=int(up(common*(norm*10**6),den).max())
    π=int(up((q+q.T)*(norm*10**6),2*den).max())
    print('rows',len(t),'m',norm,'gamma/pi ppm',γ,π,'dimensions',h,w,flush=True)
    cell=table()
    bits=torch.zeros_like(pb)
    out=torch.zeros((len(t),4),device='cuda',dtype=torch.int32)
    start=time.perf_counter()
    for j in range(len(t)):
        # Cell [s,y] indicates that s-y is an endpoint of the row at j.
        bits[ys]=u[j,:len(y)]
        cell[:len(t),:len(y)]=bits[idx]
        cell[j].zero_()
        g=torch._int_mm(cell,cell.T)
        out[j,0]=g.diagonal().max()
        g.diagonal().zero_()
        out[j,1]=g.max()
        out[j,2]=g.argmax()
        out[j,3]=cell.sum()
        if j%200==0:
            torch.cuda.synchronize()
            print(res,j,round(time.perf_counter()-start,1),flush=True)
    a=out.cpu().numpy().astype(np.int64)
    assert (a[:,1]>0).all() and (a[:,1]<=a[:,0]).all() and (a[:,3]>0).all()
    beta=up(a[:,0]*norm*10**6,sizes**2)
    delta=up(a[:,1]*norm*10**6,sizes**2)
    print('beta/delta ppm',beta.max(),delta.max(),flush=True)
    # CPU cross-check of all columns and a maximal pair for selected targets.
    for j in np.unique([0,len(t)//2,len(t)-1,beta.argmax(),delta.argmax()]):
        i=int(t[j])
        z=np.arange(5,N//2,2)
        z=z[p[z]&p[i-z]]
        assert 2*len(z)==sizes[j]
        b=np.zeros(len(p),bool);b[z]=b[i-z]=True
        assert np.array_equal(b[y],u[j,:len(y)].cpu().numpy().astype(bool))
        delta=3*z-i
        e=3*(i-z)-i
        w0=np.r_[delta,e]
        w0=w0[(w0>0)&(w0<2*N)]
        for other in {0,len(t)-1,(j+1)%len(t)}-{int(j)}:
            r=int(t[other])
            z1=np.arange(5,N//2,2)
            z1=z1[p[z1]&p[r-z1]]
            b1=np.zeros(len(p),bool);b1[z1]=b1[r-z1]=True
            assert int((b1&b).sum())==common[j,other]
            assert b1[w0].sum()==q[j,other]
        k,l=divmod(int(a[j,2]),h)
        assert k!=l and k!=j and l!=j
        def select(s):return b[np.maximum(0,s-y)]
        assert (select(t[k])&select(t[l])).sum()==a[j,1]
        d=np.array([select(s).sum() if s!=i else 0 for s in t])
        assert d.max()==a[j,0] and d.sum()==a[j,3]
    return np.column_stack((t,sizes,a[:,0:2],np.full(len(t),γ),np.full(len(t),π)))

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    step,num,div=map(int,sys.argv[1:4])
    assert 0<step and 0<div<=num<2*div and step%3
    p=prime()
    out=[matrices(p,j,step,(N*num+div-1)//div) for j in (1,2)]
    np.savez(sys.argv[4],data=np.concatenate(out),parameters=np.array([step,num,div]))
