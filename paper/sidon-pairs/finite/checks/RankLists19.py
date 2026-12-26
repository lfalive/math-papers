"""Band 19: bounded lists of largest third-target counts, both nonzero residues.
The working directory holds the SmallRows and Parity19 arrays. Pass --pilot
to process a small deterministic sample of third targets and check it by CPU.
"""
from pathlib import Path
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
import torch
from Family19 import prime
from Score19 import weights
import GoldEnergy as ge
from GoldEnergy import C,V,api
N=1<<19
FLOOR=119
LENGTH=17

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
    assert np.all(t[:-1]<t[1:]) and len(t)<10000 and 4444<=m.min()<=m.max()<10000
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
        cut[j*(j-1)//2:j*(j+1)//2]=(FLOOR*m[j]*m[:j])//4222000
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
        if j%4096==0 or j+256>=len(tests):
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
    for u in (0,5,14):
        k=np.argmax(ans[:,u].astype(np.int32)-cut)
        from math import isqrt
        j=(1+isqrt(1+8*int(k)))//2
        verify(int(k)-j*(j-1)//2,j)
    print('independent checks passed',flush=True)

def run(path,cls,pilot):
    tab=weights(path)
    v=np.arange(N,2*N,2)
    mask=(tab>=17)&(v%3==cls)
    t=v[mask]
    m=np.load(path/'row19.npy')[:,0].astype(np.int64)[mask]
    tests=v[v%3==cls]
    if pilot:tests=np.r_[tests[:512],tests[512::172]]
    table,cut=count(t,m,tests)
    audit(t,m,tests,table,cut)
    if not pilot:
        np.savez(path/f'rank19_{cls}.npz',t=t,m=m,cut=cut,table=table)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    ge.initialize()
    for cls in (1,2):
        run(Path(sys.argv[1]),cls,'--pilot' in sys.argv)
        if '--pilot' in sys.argv:break
