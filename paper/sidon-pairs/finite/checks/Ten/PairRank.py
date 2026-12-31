"""Joint two-row bounds. CUDA, torch, NumPy. No input arrays. Adapted from RankLists19 and RankMeans19."""
from pathlib import Path
import sys,time,math
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import numpy as np
import torch
import GoldEnergy as ge
from GoldEnergy import C,V,api

N=1<<16
FLOOR=115
M=714
LENGTH=10

def prime():
    p=np.ones(2*N+1,np.bool_)
    p[:2]=False
    for i in range(2,math.isqrt(2*N)+1):
        if p[i]:p[i*i::i]=False
    p[:4]=False
    return p

SOURCE=b"""
extern "C" __global__ void update(const int *q,const int *labels, const unsigned short *cut,
                                unsigned short *best,int n,int stride,int s) {
    // A 32 x 32 tile of the strict upper triangle of q+transpose(q).
    __shared__ int a[32][33];
    const int i=blockIdx.y*32, j=blockIdx.x*32, x=threadIdx.x;
    if(j<i || j>=n)return;
    for(int y=threadIdx.y;y<32;y+=8) a[y][x]=q[(j+y)*stride+i+x];
    __syncthreads();
    for(int y=threadIdx.y;y<32;y+=8){
        const int row=i+y,col=j+x;
        if(row>=col || col>=n || labels[row]==s || labels[col]==s)continue;
        unsigned int id=col*(col-1)/2+row;
        unsigned int z=q[row*stride+col]+a[x][y];
        if(z<=cut[id])continue;
        unsigned short *b=best+@LEN@*id;
        if(z<=b[@LEN@-1])continue;
        for(int k=@LEN@-1;k>0;--k){
            if(z<=b[k-1]){b[k]=z;z=0;break;}
            b[k]=b[k-1];
        }
        if(z)b[0]=z;
    }
}
"""

def count(t,m,tests):
    assert np.all(t[:-1]<t[1:]) and len(t)<12000 and M<=m.min()<=m.max()<10000
    assert len(np.unique(t%3))==1 and t[0]%3!=0 and np.all(tests%3==t[0]%3)
    assert len(np.unique(tests))==len(tests)
    p=prime()
    y=np.flatnonzero(p[:t.max()]&(np.arange(t.max())%3==3-t[0]%3))
    nv=len(y)
    h=(len(t)+63)//64*64
    op=np.zeros((h,nv+1),np.int8)
    for j in range(0,len(t),160):
        r=t[j:j+160,None]-y
        op[j:j+len(r),:nv]=p[r.clip(min=0)]&((y<N//2)|(r<N//2))
    assert np.array_equal(op[:len(t)].sum(1),m)
    op=torch.as_tensor(op,device='cuda')
    lut=np.full(2*N+2,-1,np.int32)
    lut[y]=np.arange(nv)
    n=len(t)
    cut=np.empty(n*(n-1)//2,np.uint16)
    for j in range(1,n):
        cut[j*(j-1)//2:j*(j+1)//2]=(FLOOR*m[j]*m[:j])//(M*1000)
    th=torch.as_tensor(cut,device='cuda')
    best=torch.zeros((len(cut),LENGTH),device='cuda',dtype=torch.uint16)
    labels=torch.as_tensor(t,device='cuda',dtype=torch.int32)
    mod=ge.compile_module(SOURCE.replace(b'@LEN@',str(LENGTH).encode()))
    fun=V()
    api(ge.cuda.cuModuleGetFunction,C.byref(fun),mod,b'update')
    stream=V(torch.cuda.current_stream().cuda_stream)
    start=time.perf_counter()
    print('begin',len(tests),n,len(y),m.min(),m.max(),int(t.max()),flush=True)
    for j in range(0,len(tests),256):
        targets=tests[j:j+256,None]
        iy=targets-y
        idx=lut[iy.clip(min=0)]
        u,v=np.nonzero((iy>y)&(idx>=0))
        sizes=np.bincount(u,minlength=len(targets))
        rounds=(sizes+63)//64*64
        offs=np.r_[0,rounds.cumsum()]
        sel=np.full((2,offs[-1]),nv,np.int32)
        loc=np.arange(len(u))+np.repeat(offs[:-1]-np.r_[0,sizes.cumsum()[:-1]],sizes)
        sel[0,loc]=v
        sel[1,loc]=idx[u,v]
        d=torch.as_tensor(sel,device='cuda')
        for i,k in enumerate(rounds):
            if not k:continue
            l,r=d[:,offs[i]:offs[i+1]]
            b=torch.index_select(op,1,l)
            c=torch.index_select(op,1,r)
            q=torch._int_mm(b,c.T)
            assert q.is_contiguous() and 2*k<65536
            args=[V(z.data_ptr()) for z in (q,labels,th,best)]+[C.c_int(v) for v in (n,h,tests[j+i])]
            params=(V*len(args))(*(C.addressof(o) for o in args))
            api(ge.cuda.cuLaunchKernel,fun,h//32,h//32,1,32,8,1,0,stream,params,None)
            del q,b,c
        if j%1024==0 or j+256>=len(tests):
            ge.sync()
            print(int(t[0]%3),j+len(targets),round(time.perf_counter()-start,2),flush=True)
    ans=best.cpu().numpy()
    api(ge.cuda.cuModuleUnload,mod)
    return ans,cut

def audit(t,m,tests,ans,cut):
    p=prime()
    assert ans.shape==(len(t)*(len(t)-1)//2,LENGTH)
    assert np.all(ans[:,:-1]>=ans[:,1:]) and not np.any((ans>0)&(ans<=cut[:,None]))
    def ends(k):
        u=t[k]
        x=np.flatnonzero(p[:N//2]&p[u:u-N//2:-1])
        assert 2*len(x)==m[k]
        return np.r_[x,u-x]
    def verify(i,j):
        if i>j:i,j=j,i
        x,y=ends(i),ends(j)
        sums=np.zeros(4*N,dtype=np.int64)
        for z in np.array_split(x,10):
            sums+=np.bincount((z[:,None]+y).ravel(),minlength=4*N)
        sums[2*np.intersect1d(x,y)]-=1
        sums[t[i]]=sums[t[j]]=0
        key=j*(j-1)//2+i
        v=sums[tests]
        ref=np.sort(v)[-LENGTH:][::-1].copy()
        ref[ref<=cut[key]]=0
        assert np.array_equal(ref,ans[key]),(i,j,ref,ans[key])
    for i in [0,85,len(t)//3,len(t)-123]:
        verify(i,i+101)
    for u in (0,4,8):
        k=np.argmax(ans[:,u].astype(np.int32)-cut)
        from math import isqrt
        j=(1+isqrt(1+8*int(k)))//2
        verify(int(k)-j*(j-1)//2,j)
    print('independent checks passed',flush=True)

def base_counts(t,m):
    # Return |V_i intersect V_j| + half the midpoint count + both triple counts.
    p=prime()
    ys=np.flatnonzero(p[:t.max()]&(np.arange(t.max())%3==3-t[0]%3))
    n=len(t)
    h=(n+63)//64*64
    dev='cuda'
    tot=torch.zeros((h,h),dtype=torch.int32,device=dev)
    def incidence(count,kind):
        width=(count+63)//64*64
        a=np.zeros((h,width),np.int8)
        for l in range(0,n,128):
            u=t[l:l+128,None]
            if kind==0:
                x=ys[None,:]
                z=u-x
                flag=p[z.clip(min=0)]&((x<N//2)|(z<N//2))
            elif kind==1:
                x=(u+ys)//3
                z=u-x
                flag=((u+ys)%3==0)&p[x]&p[z.clip(min=0)]&((x<N//2)|(z<N//2))
            else:
                delta=3*np.arange(1,count+1)
                x=u//2-delta
                z=u//2+delta
                flag=(x<N//2)&p[x.clip(min=0)]&p[z]
            a[l:l+len(u),:count]=flag
        if kind!=1:
            assert np.array_equal(a[:n].sum(1)*(1 if kind==0 else 2),m)
        return torch.as_tensor(a,device=dev)
    u=incidence(len(ys),0)
    w=incidence(len(ys),1)
    tot+=torch._int_mm(u,u.T)
    assert np.array_equal(tot.diagonal()[:n].cpu().numpy(),m)
    q=torch._int_mm(w,u.T)
    tot+=q
    tot+=q.T
    del q,u,w
    e=incidence(t.max()//6,2)
    tot+=torch._int_mm(e,e.T)
    del e
    b=tot[:n,:n].cpu().numpy()
    assert np.all(b>=0) and np.array_equal(b,b.T)
    return b


def certify(cls,pilot=False):
    grid=np.arange(N,2*N,2)
    t=grid[grid%3==cls]
    tests=t if not pilot else t[:400]
    p=prime()
    m=np.empty(len(t),dtype=np.int64)
    y=np.flatnonzero(p[:N//2])
    for l in range(0,len(t),128):
        m[l:l+128]=2*p[t[l:l+128,None]-y].sum(axis=1)
    assert m.min()>=M
    lst,cut=count(t,m,tests)
    audit(t,m,tests,lst,cut)
    torch.cuda.empty_cache()
    n=len(t)
    base=base_counts(t,m)
    p=prime()
    def ends(i):
        x=np.flatnonzero(p[:N//2]&p[t[i]:t[i]-N//2:-1])
        return np.r_[x,t[i]-x]
    def check(i,j):
        x,y=ends(i),ends(j)
        assert len(x)==m[i] and len(y)==m[j]
        mid=np.intersect1d(2*x-t[i],2*y-t[j]).size
        assert mid%2==0
        total=len(np.intersect1d(x,y))+mid//2
        total+=np.isin(3*x-t[i],y).sum()+np.isin(3*y-t[j],x).sum()
        assert total==base[i,j]
    for j in (1,120,n//3,n-1):check(j//2,j)
    for l in range(10,13):
        a=np.zeros((n,n),np.int32)
        for j in range(1,n):
            sl=slice(j*(j-1)//2,j*(j+1)//2)
            den=m[j]*m[:j]
            assert np.array_equal(cut[sl],FLOOR*den//(M*1000))
            total=base[j,:j]+np.maximum(lst[sl,:l-2],cut[sl,None]).sum(1,dtype=np.int64)
            a[j,:j]=a[:j,j]=((M*1000)*total+den-1)//den
        u=np.sort(np.partition(a,1-l)[:,1-l:])[:,::-1].cumsum(1)
        i,j=np.unravel_index(a.argmax(),a.shape)
        check(i,j)
        bounds=(u.max(0)+np.arange(l-1))//np.arange(1,l)

        print('mean',cls,l,'max pair',t[i],t[j],bounds.tolist(),flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    ge.initialize()
    for r in (1,2):
        certify(r, '--pilot' in sys.argv)
        torch.cuda.empty_cache()
        if '--pilot' in sys.argv:break
