"""Two-row first and second moments for terminal intervals in bands 16 to 19."""
from pathlib import Path
import os,sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
import torch
import GoldEnergy as ge
from GoldEnergy import api,C,V
from Family19 import prime
LENGTH={16:10,17:12,18:15,19:19}
MASS={16:714,17:1278,18:2328,19:4222}
SRC=b"""
__device__ int add_all(int v){
    __shared__ int sums[8];
    for(int u=16;u;u>>=1)v+=__shfl_down_sync(0xffffffffu,v,u);
    if(!(threadIdx.x&31))sums[threadIdx.x>>5]=v;
    __syncthreads();
    int w=threadIdx.x<8?sums[threadIdx.x]:0;
    for(int u=4;u;u>>=1)w+=__shfl_down_sync(0xffffffffu,w,u);
    return w;
}
extern "C" __global__ void inputrows(const signed char *a,const int *pt,const int *ids,
        signed char *z,int *one,int start,int i,int stride,int width){
    const int b=blockIdx.y,s=blockIdx.x,j=ids[start+b],r=i+j-s;
    const bool base=s==i,mid=base&&((i-j)%2==0);
    const bool skip=j==i || s==j || (!base && r>=0 && r<=s);
    const int sx=base?i-j:s-j,sy=base?0:i-s;
    const signed char *p=a+i*width;
    int sum=0;
    for(int k=threadIdx.x;k<stride;k+=256){
        const int y=pt[(start+b)*@MAX@+k];
        int v=0;
        if(y && !skip){
            v=p[y+sx]+p[y+sy];
            if(mid)v+=p[y+(i-j)/2];
        }
        z[(b*@H@+s)*stride+k]=v;
        sum+=v;
    }
    int val=add_all(sum);
    if(!threadIdx.x)one[b*@H@+s]=val;
}
// Sum the largest l-3 cross terms in one row, ignoring the mandatory
// column and the diagonal. A warp owns one complete row in registers.
extern "C" __global__ void moments(const int *g,int *two,int i){
    const int x=threadIdx.x&31;
    const int row=blockIdx.x*8+(threadIdx.x>>5);
    const int s=row%@H@;
    const int *p=g+row*@H@;
    if(s==i){
        if(!x)two[row]=p[i];
        return;
    }
    int a[@H@/32],hi=0;
    #pragma unroll
    for(int j=0;j<@H@/32;j++){
        int y=x+32*j;
        a[j]=(y==i || y==s)?0:p[y];
        hi=max(hi,a[j]);
    }
    for(int k=16;k;k>>=1)hi=max(hi,__shfl_xor_sync(0xffffffffu,hi,k));
    int lo=0;
    while(lo<hi){
        int h=(lo+hi)>>1;
        int n=0;
        #pragma unroll
        for(int j=0;j<@H@/32;j++)n+=(a[j]>h);
        for(int k=16;k;k>>=1)n+=__shfl_xor_sync(0xffffffffu,n,k);
        if(n>=@NUM@)lo=h+1;
        else hi=h;
    }
    int sum=0;
    #pragma unroll
    for(int j=0;j<@H@/32;j++)sum+=max(a[j]-lo,0);
    for(int k=16;k;k>>=1)sum+=__shfl_down_sync(0xffffffffu,sum,k);
    if(!x)two[row]=p[s]+2*p[i]+@NUM@*lo+sum;
}
"""
def launch(handle,grid,*vals):
    args=[V(val.data_ptr()) if isinstance(val,torch.Tensor) else C.c_int(val) for val in vals]
    params=(V*len(args))(*(C.addressof(q) for q in args))
    stream=V(torch.cuda.current_stream().cuda_stream)
    api(ge.cuda.cuLaunchKernel,handle,*grid,1,256,1,1,0,stream,params,None)

def run(h,r,path,k0):
    N=1<<k0
    l0=LENGTH[k0]
    scale=MASS[k0]
    gap=6 if k0==19 else 2
    p=prime()
    goal=np.arange(2*N-gap*h,2*N,2)
    t=goal[goal%3==r] if gap==6 else goal
    assert len(t)==h and h%32==0 and 32<=h<=1024 and 2*N-2*gap*h>=3*N//2
    low=np.flatnonzero(p[:N//2])
    if gap==6:low=low[low%3==3-r]
    op=p[t[:,None]-low]
    m=op.sum(1)
    assert np.array_equal(2*m,np.load(path/f'row{k0}.npy')[(t-N)//2,0])
    l=(max(m)+63)//64*64
    assert l*9<65536
    points=np.zeros((h,l),np.int32)
    ix=m.argsort()
    for i,j in enumerate(ix):points[i,:m[j]]=low[op[j]]//gap+h
    d='cuda'
    ids=torch.as_tensor(ix.astype(np.int32),device=d)
    rows=torch.as_tensor(points,device=d)
    k=(N//2)//gap+2*h+2
    table=torch.zeros((h,k),device=d,dtype=torch.int8)
    table[:,low//gap+h]=torch.as_tensor(op,device=d,dtype=torch.int8)
    ans=torch.zeros((2,h,h),device=d,dtype=torch.int64)
    mod=ge.compile_module(SRC.replace(b'@NUM@',str(l0-3).encode()).replace(b'@H@',str(h).encode()).replace(b'@MAX@',str(l).encode()))
    f,g=V(),V()
    for v,name in ((f,b'inputrows'),(g,b'moments')):
        api(ge.cuda.cuModuleGetFunction,C.byref(v),mod,name)
    batch=32
    st=torch.empty((2,batch,h),device=d,dtype=torch.int32)
    z0=torch.empty(batch*h*l,device=d,dtype=torch.int8)
    mat=torch.empty((batch,h,h),device=d,dtype=torch.int32)
    start=time.perf_counter()
    for i in range(h):
        for off in range(0,h,batch):
            stride=(int(m[ix[off+batch-1]])+63)//64*64
            z=z0[:batch*h*stride].view(batch,h,stride)
            launch(f,(h,batch),table,rows,ids,z,st[0],off,i,stride,k)
            for x,out in zip(z.unbind(0),mat.unbind(0)):
                torch._int_mm(x,x.T,out=out)
            launch(g,(batch*h//8,1),mat,st[1],i)
            base=st[:,:,i].clone()
            st[:,:,i]=0
            ans[:,i,off:off+batch]=base+st.topk(l0-2,dim=2).values.sum(2)
        if i%64==0:
            ge.sync()
            print('step',r,i,time.perf_counter()-start,flush=True)
    raw=ans.cpu().numpy()[:,:,ix.argsort()]
    api(ge.cuda.cuModuleUnload,mod)
    for z in raw:assert not z.diagonal().any() and z.min()>=0
    def ceildiv(x,y):return (x+y-1)//y
    first=ceildiv(raw[0]*(scale*1000),4*m[:,None]*m[None,:])
    second=ceildiv(raw[1]*(scale**2*1000),16*m[:,None]**2*m[None,:])
    np.savez(path/f'joint{k0}_{r}_{h}.npz',t=t,m=m,raw=raw,first=first,second=second)
    for x in (first,second):
        s=np.sort(np.partition(x,-18)[:,-18:])[:,::-1].cumsum(1)
        print(k0,h,r,ceildiv(s.max(0),np.arange(1,19)).tolist(),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    ge.initialize()
    for k0 in map(int,sys.argv[3:]):
        for r in ((1,2) if k0==19 else (0,)):
            run(int(sys.argv[2]),r,Path(sys.argv[1]),k0)
