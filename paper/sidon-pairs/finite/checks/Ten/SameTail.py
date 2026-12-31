"""Upper tails of x+y on two prime rows. Integer matrix products, independent direct checks."""
from pathlib import Path
import sys, time, math
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
import torch
from PairRank import prime, N, M, ge, C, V, api

LAM=155
SRC=b"""
extern "C" __global__ void tail(const int *dots, const unsigned short *cut,
                               unsigned int *count,unsigned int *square, int total) {
    const int j=blockIdx.x*blockDim.x+threadIdx.x;
    if (j>=total)return;
    const unsigned int z=dots[j],a=cut[j];
    if (z>a) {
        count[j]+=(z-a);
        square[j]+=(z-a)*(z-a);
    }
}
"""
def certify(r,pilot):
    p=prime()
    t=np.arange(N,2*N,2)
    t=t[t%3==r]
    y=np.flatnonzero(p[:2*N]&(np.arange(2*N)%3==3-r))
    ny=len(y)
    n=len(t);h=(n+63)//64*64
    op=np.zeros((h,ny+1),np.int8)
    for base in range(0,n,128):
        z=t[base:base+128,None]-y
        op[base:base+len(z),:ny]=p[z.clip(min=0)]&((y<N//2)|(z<N//2))
    m=op[:n].sum(1)
    assert m.min()>=M and m.max()<=1660
    assert h*h<2**31 and ny<2**16
    # z<=1660, sum z=m_i m_j. Integer bound for the two accumulation arrays.
    assert all(d*(1661-LAM*d//10**6) < 2**32 for d in range(1660**2+1))
    cut=np.full((h,h),65535,np.uint16)
    for i in range(0,n,256):
        u=m[i:i+256,None]*m
        cut[i:i+len(u),:n]=LAM*u//10**6
    lut=np.full(2*N+1,-1,np.int32)
    lut[y]=np.arange(ny)
    pts=np.arange(4 if r==1 else 2,4*N,6)
    if pilot:pts=pts[::128]
    op=torch.as_tensor(op,device='cuda')
    th=torch.as_tensor(cut,device='cuda')
    ct=torch.zeros((h,h),device='cuda',dtype=torch.uint32)
    sq=torch.zeros_like(ct)
    mod=ge.compile_module(SRC)
    fun=V();api(ge.cuda.cuModuleGetFunction,C.byref(fun),mod,b'tail')
    stream=V(torch.cuda.current_stream().cuda_stream)
    start=time.perf_counter()
    print('begin',r,n,h,m.min(),m.max(),len(pts),flush=True)
    for j in range(0,len(pts),256):
        x=pts[j:j+256,None]-y
        idx=lut[x.clip(0,2*N)]
        u,v=np.nonzero(idx>=0)
        sizes=np.bincount(u,minlength=len(x))
        widths=(sizes+63)//64*64
        off=np.r_[0,widths.cumsum()]
        sel=np.full((2,off[-1]),ny,np.int32)
        loc=np.arange(len(u))+np.repeat(off[:-1]-np.r_[0,sizes.cumsum()[:-1]],sizes)
        sel[0,loc]=v
        sel[1,loc]=idx[u,v]
        d=torch.as_tensor(sel,device='cuda')
        for i,k in enumerate(widths):
            if not k:continue
            l,rr=d[:,off[i]:off[i+1]]
            b=torch.index_select(op,1,l)
            c=torch.index_select(op,1,rr)
            dots=torch._int_mm(b,c.T)
            assert k<65536 and dots.is_contiguous() and dots.dtype==torch.int32
            args=[V(z.data_ptr()) for z in (dots,th,ct,sq)]+[C.c_int(h*h)]
            params=(V*len(args))(*(C.addressof(o) for o in args))
            api(ge.cuda.cuLaunchKernel,fun,h*h//256,1,1,256,1,1,0,stream,params,None)
            del dots,b,c
        if j%4096==0 or j+256>=len(pts):
            ge.sync()
            print(r,j+len(x),round(time.perf_counter()-start,2),flush=True)
    del op,th
    count=ct.cpu().numpy()[:n,:n]
    square=sq.cpu().numpy()[:n,:n]
    del ct,sq
    api(ge.cuda.cuModuleUnload,mod)
    torch.cuda.empty_cache()
    def audit(i,j):
        def ends(a):
            x=np.flatnonzero(p[:N//2]&p[t[a]:t[a]-N//2:-1])
            return np.r_[x,t[a]-x]
        x,y0=ends(i),ends(j)
        z=np.bincount((x[:,None]+y0).ravel(),minlength=6*N)[pts]
        q=np.maximum(0,z-cut[i,j])
        assert q.sum()==count[i,j] and q@q==square[i,j]
    for i in (1,121,n//3,n-2):audit(i,i+1)
    best=[(-1,None),(-1,None)]
    for i in range(0,n,128):
        den=m[i:i+128,None]*m
        for kind,arr in enumerate((count,square)):
            a=arr[i:i+128].astype(np.int64)
            np.fill_diagonal(a[:,i:],0)
            if not kind:val=(a*10**6+den*M-1)//(den*M)
            else:
                z=den*den*M
                assert a.max()<9000000
                val=(a*10**12+z-1)//z
            if val.max()>best[kind][0]:
                i0,j0=np.unravel_index(val.argmax(),val.shape)
                best[kind]=(int(val.max()),(int(i+i0),int(j0)))
    for kind,(v,(i,j)) in enumerate(best):
        audit(i,j)
        print('CAP',r,kind,v,t[i],t[j],m[i],m[j],count[i,j],square[i,j],flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    ge.initialize()
    try:
        for r in (1,2):
            certify(r,'--pilot' in sys.argv)
            if '--pilot' in sys.argv:break
    finally:
        api(ge.cuda.cuDevicePrimaryCtxRelease_v2,0)
