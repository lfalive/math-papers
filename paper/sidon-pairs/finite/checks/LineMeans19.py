"""Integer aggregation of three-target incidences in the score >= 1/2 family."""
from pathlib import Path
import sys,time,torch
from Family19 import prime
from Score19 import weights
N=1<<19
p=prime()
import numpy as np
from Line19 import c1,c2

def check(r0,a,m,cnt,mid,third,scores):
    assert len(a)==(4517 if r0==1 else 4666)
    den=2*m[:,None]*m[None,:]
    assert m.min()>=4510 and m.max()<=7184
    assert np.array_equal(cnt.diagonal(),m) and np.array_equal(mid.diagonal(),m)
    assert np.all(scores>=0) and np.all(cnt>=0) and np.all(mid>=0) and np.all(third>=0)
    def upper(v):
        zz=(v*4222000000+den-1)//den
        np.fill_diagonal(zz,0)
        return zz
    z=upper(third+third.T)
    x=upper(2*cnt+mid)+1000*scores
    np.fill_diagonal(x,0)
    assert z.max()<=26000
    for g,bounds in [(x,c1),(x+2*z,c2)]:
        vec=np.sort(np.partition(g,-16)[:,-16:])[:,::-1].cumsum(1).max(0)
        assert np.all(vec<=np.asarray(bounds)*np.arange(1,17)*1000),vec
    print('PASS',r0,len(m),int(x.max()),int(z.max()))

def samples(t,m,b,cnt,mid,third):
    # Count by scanning a V_i column, not by splitting the prime pairs of k.
    for idx in (0,len(t)//3,len(t)//2,len(t)-1):
        other=(idx+117)%len(t)
        i,j=int(t[idx]),int(t[other])
        def ends(u):
            x=np.flatnonzero(p[:N//2]&p[u:u-N//2:-1])
            return np.r_[x,u-x]
        X,Y=ends(i),ends(j)
        assert (len(X),len(Y))==(m[idx],m[other])
        mark=np.zeros(2*N+1,np.bool_)
        mark[Y]=True
        assert mark[X].sum()==cnt[idx,other]
        assert np.isin(2*X-i,2*Y-j).sum()==mid[idx,other]
        assert np.isin(X,3*Y-j).sum()==third[idx,other]
        vals=[]
        for q in range(0,len(t),64):
            k=t[q:q+64,None]
            z=k-X[None,:]
            vals.extend((mark[z.clip(min=0)]&(z!=X)).sum(1).tolist())
        vals[idx]=vals[other]=0
        den=len(X)*len(Y)
        scores=[(x*4222000+den-1)//den for x in vals]
        expected=min(15*q+sum(max(0,s-q) for s in scores) for q in range(100,171,10))
        assert b[idx,other]==expected
    print('PASS four independent pairs')
def combine(t,p):
    a=1<<19
    n=len(t)
    x=np.arange(a//2,dtype=np.int64)
    rows=[]
    for k in t:
        u=x[p[:a//2]&p[k:k-a//2:-1]]
        rows.append(np.r_[u,k-u])
    m=np.array(list(map(len,rows)),np.int64)
    print('range',min(m),max(m))
    import torch
    ys=np.flatnonzero(p).astype(np.int64)
    cols=(len(ys)+63)//64*64
    h=(n+63)//64*64
    def gpu(z,ty=torch.int32):return torch.as_tensor(z,dtype=ty,device='cuda')
    pb=gpu(p,torch.int8)
    y=gpu(ys)
    def plain():
        return torch.zeros((h,cols),device='cuda',dtype=torch.int8)
    U=plain();W=plain()
    tg=gpu(t)
    for l in range(0,len(t),256):
        j=tg[l:l+256,None]
        b=(j-y).clamp(min=0)
        U[l:l+len(j),:len(y)]=pb[b]*((y<a//2)|(b<a//2)).to(torch.int8)
        x=(j+y)//3
        b=(j-x).clamp(min=0)
        W[l:l+len(j),:len(y)]=pb[b]*pb[x]*(((j+y)%3==0)&((x<a//2)|(b<a//2))).to(torch.int8)
    def mul(x,y):
        return torch._int_mm(x,y.T)[:n,:n].cpu().numpy().astype(np.int64)
    cnt=mul(U,U);third=mul(U,W)
    assert np.array_equal(cnt.diagonal(),m)
    # At half-sum (t+j)/2, equality x+y=(t+j)/2 is equality of
    # distances from the respective row centers under reflection.
    ix=np.unique(np.concatenate([2*v-k for v,k in zip(rows,t)]))
    cols=(len(ix)+63)//64*64
    off=np.zeros((h,cols),np.int8)
    for j,(k,v) in enumerate(zip(t,rows)):
        off[j,np.searchsorted(ix,2*v-k)]=1
    del U,W
    a0=gpu(off,torch.int8)
    mid=mul(a0,a0)
    assert np.array_equal(mid.diagonal(),m)
    return cnt,mid,third
def one(path,r,tab):
    low=32
    m=np.load(path/'row19.npy')[:,0].astype(np.int64)
    v=np.arange(N,2*N,2)
    mask=(tab>=low)&(v%3==r)
    t=v[mask]
    a=m[mask].astype(np.int64)
    lo=len(t)
    print('size',len(t),t.max(),flush=True)
    def gpu(x,t=torch.int32):return torch.as_tensor(x,device='cuda',dtype=t)
    pb=gpu(p,torch.int8)
    tg=gpu(t)
    ag=gpu(a)
    mm=ag[:,None]*ag[None,:]
    start=time.perf_counter()
    h=(lo+63)//64*64

    thr=torch.arange(100,171,10,device='cuda',dtype=torch.int32)
    acc=torch.zeros((len(thr),lo,lo),device='cuda',dtype=torch.int32)
    assert 4510<=a.min()<=a.max()<=7184
    for j,k in enumerate(t):
        x=np.flatnonzero(p[:k//2]&p[k:k//2:-1])
        y=k-x
        w=(len(x)+63)//64*64
        def make(ar):
            ys=gpu(ar)
            b=torch.zeros((h,w),device='cuda',dtype=torch.int8)
            for u in range(0,lo,3000):
                v=tg[u:u+3000,None]-ys[None,:]
                b[u:min(u+3000,lo),:len(x)]=pb[v.clamp(min=0)]*((v<N//2)|(ys<N//2)).to(torch.int8)
            return b
        b=make(x);c=make(y)
        prod=torch._int_mm(b,c.T)
        prod=(prod+prod.T)[:lo,:lo]
        prod[j]=0;prod[:,j]=0;prod.fill_diagonal_(0)

        score=((prod.long()*4222000+mm-1)//mm).int()
        acc+=(score-thr[:,None,None]).clamp(min=0)
        if j%256==0:
            print(j,round(time.perf_counter()-start,2),int((acc+15*thr[:,None,None]).amin(0).max()),flush=True)
    b=(acc+15*thr[:,None,None]).amin(0).cpu().numpy()
    cnt,mid,third=combine(t,p)
    check(r,t,a,cnt,mid,third,b)
    samples(t,a,b,cnt,mid,third)
    if '--store' in sys.argv:
        np.savez(path/f'line{r}_{low}.npz',t=t,m=a,cnt=cnt,mid=mid,third=third,cost=b)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    path=Path(sys.argv[1])
    tab=weights(path)
    for r in (1,2):one(path,r,tab)
