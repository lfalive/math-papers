"""Full two-row ranking for pairs involving the mixed class or both pure classes."""
import time
import sys
import numpy as np
import torch
from PairRank import N,M,prime,ge,C,V,api

H=11
DEVICE='cuda'
KERNEL=b"""
extern "C" __global__ void rank(const int *dots,const unsigned short *cut,
                                const int *labels,const int *others,
                                unsigned short *best,int stride,int total,int goal){
    int id=blockIdx.x*blockDim.x+threadIdx.x;
    if(id>=total)return;
    int a=id/stride,b=id%stride;
    unsigned z=dots[id];
    if(z<=cut[id]||labels[a]==goal||others[b]==goal||labels[a]==others[b])return;
    unsigned short *v=best+id;
    if(z<=v[10*total])return;
    for(int i=10;i>0;--i){
        unsigned u=v[(i-1)*total];
        if(z<=u){v[i*total]=z;return;}
        v[i*total]=u;
    }
    *v=z;
}
"""

def product(x,y):
    assert x.shape[1]==y.shape[1] and x.shape[1]<65536
    return torch._int_mm(x,y.T)


def incidence(t,y,p,mode):
    h=(len(t)+63)//64*64
    w=(len(y)+64)//64*64
    a=np.zeros((h,w),np.int8)
    for i in range(0,len(t),96):
        u=t[i:i+96,None]
        if mode==0:
            x=y[None,:]
            z=u-x
            cond=True
        elif mode==1:
            x=(u+y)//3
            z=u-x
            cond=(u+y)%3==0
        else:
            x=u//2-y
            z=u//2+y
            cond=True
        a[i:i+len(u),:len(y)]=cond&p[x.clip(min=0)]&p[z.clip(min=0)]&((x<N//2)|(z<N//2))
    return torch.as_tensor(a,device=DEVICE)


def base(A,B,y,p):
    same=np.array_equal(A,B)
    x=incidence(A,y,p,0)
    z=x if same else incidence(B,y,p,0)
    a=x.sum(1)[:len(A)].cpu().numpy()
    b=z.sum(1)[:len(B)].cpu().numpy()
    assert M<=min(a.min(),b.min()) and max(a.max(),b.max())<8000
    s=product(x,z)
    left=product(incidence(A,y,p,1),z)
    s+=left
    if same:s+=left.T
    else:s+=product(x,incidence(B,y,p,1))
    del left
    for off in range(0,N,8192):
        d=np.arange(off+1,min(N,off+8193))
        u=incidence(A,d,p,2)
        v=u if same else incidence(B,d,p,2)
        s+=product(u,v)
        del u,v
    out=s.cpu().numpy()[:len(A),:len(B)]
    assert out.min()>=0
    return a,b,x,z,out


def run(r,q,pilot):
    p=prime()
    t=np.arange(N,2*N,2)
    A=t[t%3==r]
    B=t[t%3==q]
    # For a pair in different pure types, every possible goal is mixed.
    # For a pure and a mixed row, a goal has either the pure type or the mixed type.
    goals=t if r==q==0 else t[(t%3==0)|((q==0)&(t%3==r))]
    assert len(A)<=10923 and len(B)<=10923 and len(goals)>10000
    if pilot:goals=goals[:320]
    y=np.flatnonzero(p)
    a,b,x,z,f=base(A,B,y,p)
    print('begin',r,q,len(A),len(B),len(goals),a.min(),a.max(),b.min(),b.max(),flush=True)
    h,l=x.shape[0],z.shape[0]
    assert H*h*l<2**31
    ar=np.full(h,-1,np.int32)
    br=np.full(l,-1,np.int32)
    ar[:len(A)]=A
    br[:len(B)]=B
    aa=torch.as_tensor(ar,device=DEVICE)
    bb=torch.as_tensor(br,device=DEVICE)
    floor=90 if q else 48
    cut=np.full((h,l),65535,np.uint16)
    for j in range(0,len(A),128):
        u=a[j:j+128,None]*b
        cut[j:j+len(u),:len(B)]=floor*u//(1000*M)
    th=torch.as_tensor(cut,device=DEVICE)
    lut=np.full(2*N+1,-1,np.int32)
    lut[y]=np.arange(len(y))
    eligible=np.flatnonzero((y%3!=r) if r else np.ones(len(y),np.bool_))
    assert not r or np.all(y[eligible]%3==3-r)
    torch.cuda.empty_cache()
    best=torch.zeros((H,h,l),device=DEVICE,dtype=torch.uint16)
    mod=ge.compile_module(KERNEL)
    fn=V()
    api(ge.cuda.cuModuleGetFunction,C.byref(fn),mod,b'rank')
    stream=V(torch.cuda.current_stream().cuda_stream)
    start=time.perf_counter()
    for j in range(0,len(goals),256):
        ss=goals[j:j+256,None]
        iy=ss-y[eligible]
        idx=lut[iy.clip(min=0)]
        u,v=np.nonzero((iy!=y[eligible])&(idx>=0))
        size=np.bincount(u,minlength=len(ss))
        k=(size+63)//64*64
        off=np.r_[0,k.cumsum()]
        xy=np.full((2,off[-1]),len(y),np.int32)
        pos=np.arange(len(u))+np.repeat(off[:-1]-np.r_[0,size.cumsum()[:-1]],size)
        xy[0,pos]=eligible[v]
        xy[1,pos]=idx[u,v]
        slots=torch.as_tensor(xy,device=DEVICE)
        for i,size_i in enumerate(k):
            if not size_i:continue
            c,d=slots[:,off[i]:off[i+1]]
            dots=product(torch.index_select(x,1,c),torch.index_select(z,1,d))
            assert dots.is_contiguous()
            args=[V(w.data_ptr()) for w in (dots,th,aa,bb,best)]
            args+=[C.c_int(w) for w in (l,h*l,ss[i,0])]
            params=(V*len(args))(*(C.addressof(w) for w in args))
            api(ge.cuda.cuLaunchKernel,fn,h*l//256,1,1,256,1,1,0,stream,params,None)
            del dots
        if j%2048==0 or j+256>=len(goals):
            ge.sync()
            print('step',r,q,j+len(ss),round(time.perf_counter()-start,2),flush=True)
    api(ge.cuda.cuModuleUnload,mod)
    del th,x,z
    matrix=best.cpu().numpy()[:,:len(A),:len(B)]
    del best
    torch.cuda.empty_cache()
    def endpoints(t0):
        lo=np.flatnonzero(p[:N//2]&p[t0:t0-N//2:-1])
        return np.r_[lo,t0-lo]
    def audit(i,j):
        x0,y0=endpoints(A[i]),endpoints(B[j])
        assert len(x0)==a[i] and len(y0)==b[j]
        mid=np.intersect1d(2*x0-A[i],2*y0-B[j]).size
        assert mid%2==0
        cost=np.intersect1d(x0,y0).size+mid//2
        cost+=np.isin(3*x0-A[i],y0).sum()+np.isin(3*y0-B[j],x0).sum()
        assert cost==f[i,j]
        sums=np.zeros(4*N,np.int64)
        for u in np.array_split(x0,16):
            sums+=np.bincount((u[:,None]+y0).ravel(),minlength=4*N)
        sums[2*np.intersect1d(x0,y0)]-=1
        sums[A[i]]=sums[B[j]]=0
        ans=np.sort(sums[goals])[-H:][::-1].copy()
        ans[ans<=cut[i,j]]=0
        assert np.array_equal(ans,matrix[:,i,j])
    for i in (1,117,len(A)//3,len(A)-9):audit(i,i+1)
    bestVal=np.zeros(H+1,np.int64)
    idx={}
    for i in range(0,len(A),128):
        den=a[i:i+128,None]*b
        t0=f[i:i+128].astype(np.int64)
        th=cut[i:i+len(t0),:len(B)]
        assert np.array_equal(th,floor*den//(1000*M))
        for k in range(H+1):
            if k:
                v=matrix[k-1,i:i+len(t0)]
                assert np.all((v==0)|(v>th))
                if k>1:assert np.all(v<=matrix[k-2,i:i+len(t0)])
                t0+=np.maximum(v,th)
            val=(1000*M*t0+den-1)//den
            if r==q:np.fill_diagonal(val[:,i:],0)
            if val.max()>bestVal[k]:
                u,j=np.unravel_index(val.argmax(),val.shape)
                bestVal[k]=val[u,j]
                idx[k]=(i+u,j)
    for k,(i,j) in idx.items():audit(i,j)
    print('rank',r,q,bestVal.tolist(),flush=True)
    print('where',r,q,[(int(A[i]),int(B[j])) for i,j in idx.values()],flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    ge.initialize()
    try:
        for r,q in ((1,2),(1,0),(2,0),(0,0)):
            run(r,q,'--pilot' in sys.argv)
            torch.cuda.empty_cache()
    finally:
        api(ge.cuda.cuDevicePrimaryCtxRelease_v2,0)
