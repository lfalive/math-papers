"""Remaining ordered pairs of endpoint laws in band 16 for 2x+y.
1 and 2 denote pure target residues. 4 and 5 denote the two half-rows of
a mixed label, with endpoint residue 1 and 2 respectively.
"""
import time
import sys
import numpy as np
import torch
from DoubleTail import prime,N,M,ge,C,V,api,SRC,LAM

CASES=((1,2),(2,1),(1,4),(2,4),(4,1),(4,2),(4,4),(4,5))

def row(r,p):
    labels=np.arange(N,2*N,2)
    labels=labels[labels%3==(r if r<=2 else 0)]
    colour=3-r if r<=2 else r-3
    y=np.flatnonzero(p[:2*N]&(np.arange(2*N)%3==colour))
    n=len(labels)
    h=(n+63)//64*64
    op=np.zeros((h,len(y)+1),np.int8)
    for i in range(0,n,128):
        z=labels[i:i+128,None]-y
        op[i:i+len(z),:len(y)]=p[z.clip(min=0)]&((y<N//2)|(z<N//2))
    m=op[:n].sum(1)
    assert m.min()>=M and m.max()<=1660
    return labels,y,m,torch.as_tensor(op,device='cuda')


def certify(r,q,pilot):
    p=prime()
    A,x,a,left=row(r,p)
    B,y,b,right=row(q,p)
    h=left.shape[0]
    assert h==right.shape[0] and h*h<2**31 and len(x)+len(y)<65536
    assert (r>=4 and q>=4)==np.array_equal(A,B)
    cut=np.full((h,h),65535,np.uint16)
    for i in range(0,len(A),256):
        z=a[i:i+256,None]*b
        cut[i:i+len(z),:len(B)]=LAM*z//10**6
    lut=np.full(2*N+1,-1,np.int32)
    lut[y]=np.arange(len(y))
    assert np.all(x%6==x[0]%6) and np.all(y%6==y[0]%6)
    pts=np.arange((2*x[0]+y[0])%6,6*N,6)
    if pilot:pts=pts[::512]
    th=torch.as_tensor(cut,device='cuda')
    ct=torch.zeros((h,h),device='cuda',dtype=torch.uint32)
    sq=torch.zeros_like(ct)
    mod=ge.compile_module(SRC)
    fun=V()
    api(ge.cuda.cuModuleGetFunction,C.byref(fun),mod,b'tail')
    stream=V(torch.cuda.current_stream().cuda_stream)
    start=time.perf_counter()
    print('begin',r,q,len(A),len(B),a.min(),a.max(),b.min(),b.max(),len(pts),flush=True)
    for j in range(0,len(pts),256):
        z=pts[j:j+256,None]-2*x
        idx=lut[z.clip(0,2*N)]
        u,v=np.nonzero(idx>=0)
        sizes=np.bincount(u,minlength=len(z))
        widths=(sizes+63)//64*64
        off=np.r_[0,widths.cumsum()]
        sel=np.full((2,off[-1]),np.array([[len(x)],[len(y)]]),np.int32)
        loc=np.arange(len(u))+np.repeat(off[:-1]-np.r_[0,sizes.cumsum()[:-1]],sizes)
        sel[0,loc]=v
        sel[1,loc]=idx[u,v]
        d=torch.as_tensor(sel,device='cuda')
        for i,k in enumerate(widths):
            if not k:continue
            l,rr=d[:,off[i]:off[i+1]]
            bc=torch.index_select(left,1,l)
            cc=torch.index_select(right,1,rr)
            dots=torch._int_mm(bc,cc.T)
            assert k<65536 and dots.is_contiguous() and dots.dtype==torch.int32
            args=[V(o.data_ptr()) for o in (dots,th,ct,sq)]+[C.c_int(h*h)]
            params=(V*len(args))(*(C.addressof(o) for o in args))
            api(ge.cuda.cuLaunchKernel,fun,h*h//256,1,1,256,1,1,0,stream,params,None)
            del dots,bc,cc
        if j%8192==0 or j+256>=len(pts):
            ge.sync()
            print('step',r,q,j+len(z),round(time.perf_counter()-start,2),flush=True)
    del left,right,th
    count=ct.cpu().numpy()[:len(A),:len(B)]
    square=sq.cpu().numpy()[:len(A),:len(B)]
    del ct,sq
    api(ge.cuda.cuModuleUnload,mod)
    torch.cuda.empty_cache()
    def ends(label,kind):
        lo=np.flatnonzero(p[:N//2]&p[label:label-N//2:-1])
        both=np.r_[lo,label-lo]
        return both if kind<4 else both[both%3==kind-3]
    def audit(i,j):
        u,v=ends(A[i],r),ends(B[j],q)
        assert len(u)==a[i] and len(v)==b[j]
        z=np.bincount((2*u[:,None]+v).ravel(),minlength=6*N)[pts]
        w=np.maximum(0,z-cut[i,j])
        assert w.sum()==count[i,j] and w@z==square[i,j]
    for i in (0,151,len(A)//3,len(A)-3):audit(i,i+1)
    best=[(-1,None),(-1,None)]
    for i in range(0,len(A),128):
        den=a[i:i+128,None]*b
        for kind,arr in enumerate((count,square)):
            v=arr[i:i+128].astype(np.int64)
            if r>=4 and q>=4:np.fill_diagonal(v[:,i:],0)
            if not kind:val=(v*10**6+den*M-1)//(den*M)
            else:
                z=den*den*M
                assert v.max()<9000000
                val=(v*10**12+z-1)//z
            if val.max()>best[kind][0]:
                i0,j0=np.unravel_index(val.argmax(),val.shape)
                best[kind]=(int(val.max()),(int(i+i0),int(j0)))
    for kind,(v,(i,j)) in enumerate(best):
        audit(i,j)
        print('CAP',r,q,kind,v,A[i],B[j],a[i],b[j],count[i,j],square[i,j],flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    assert all(d*(1661-LAM*d//10**6)<2**32 for d in range(1660**2+1))
    ge.initialize()
    try:
        for r,q in CASES:
            certify(r,q,'--pilot' in sys.argv)
            torch.cuda.empty_cache()
    finally:
        api(ge.cuda.cuDevicePrimaryCtxRelease_v2,0)
