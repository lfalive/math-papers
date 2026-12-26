"""A lower-score target against two higher-score rows. See Bridge19.md.
Use --check to reuse the scratch arrays from the same computation.
"""
from pathlib import Path
import time,sys
import torch,numpy as np
from Family19 import prime
N=1<<19
def search(path,cls,threshold,tab):
 m=np.load(path/'row19.npy')[:,0].astype(np.int64)
 v=np.arange(N,2*N,2)
 mask=(tab>=threshold)&(v%3==cls)
 t=v[mask]
 a=m[mask]
 tests=v[(v%3==cls)&~mask]
 p=prime()
 y=np.flatnonzero(p[:t.max()]&(np.arange(t.max())%3==3-cls))
 nv=len(y)
 h=(len(t)+63)//64*64
 op=np.zeros((h,nv),np.int8)
 for j in range(0,len(t),160):
    r=t[j:j+160,None]-y
    op[j:j+len(r)]=p[r.clip(min=0)]&((y<N//2)|(r<N//2))
 assert np.array_equal(op[:len(t)].sum(1),a)
 op=torch.as_tensor(np.hstack((op,np.zeros((h,1),np.int8))),device='cuda')
 lut=np.full(2*N+2,-1,np.int32);lut[y]=np.arange(len(y))
 clock=time.perf_counter()
 mx=torch.zeros((h,h),dtype=torch.int32,device='cuda')
 print('start',nv,len(t),len(tests),h,min(a),max(a),flush=True)
 cols=0
 for j in range(0,len(tests),256):
    targets=tests[j:j+256,None]
    iy=targets-y
    idx=lut[iy.clip(min=0)]
    mask=(iy>y)&(idx>=0)
    u,v0=np.nonzero(mask)
    count=np.bincount(u,minlength=len(targets))
    vv=idx[u,v0]
    cols+=len(u)
    rounds=(count+63)//64*64
    offs=np.r_[0,rounds.cumsum()]
    sel=np.full((2,offs[-1]),nv,np.int32)
    loc=np.arange(len(u))+np.repeat(offs[:-1]-np.r_[0,count.cumsum()[:-1]],count)
    sel[0,loc]=v0;sel[1,loc]=vv
    d=torch.as_tensor(sel,device='cuda')
    for i,k in enumerate(rounds):
       if k:
          l,r=d[:,offs[i]:offs[i+1]]
          b=torch.index_select(op,1,l)
          c=torch.index_select(op,1,r)
          q=torch._int_mm(b,c.T)
          torch.maximum(mx,q+q.T,out=mx)
    if (j//256)%16==0 or j+256>=len(tests):
       s=mx[:len(t),:len(t)].cpu().numpy().astype(np.int64)
       np.fill_diagonal(s,0)
       print(cls,j,round(time.perf_counter()-clock,3),int(cols/(j+len(targets))),max(rounds),round(np.max(4222*s/(a[:,None]*a[None,:])),6),flush=True)
 return s

from Score19 import weights
from Bridge19 import COST
def certify(path,q,cls,tab=None):
    ar=np.load(path/f'line{cls}_{q}.npz')
    out=np.load(path/f'outer{cls}_{q}.npy')
    mm=ar['m'].astype(np.int64)
    t=ar['t']
    den=2*mm[:,None]*mm[None,:]
    if tab is not None:
        grid=np.arange(1<<19,1<<20,2)
        assert np.array_equal(t,grid[(grid%3==cls)&(tab>=q)])
    assert out.shape==den.shape and np.all(out==out.T) and not out.diagonal().any() and out.min()>=0
    base=4222000*(2*ar['cnt'].astype(np.int64)+ar['mid']+2*(ar['third'].astype(np.int64)+ar['third'].T))
    b=ar['cost']
    assert np.all(base>=0) and np.all(b>=1500)
    assert np.array_equal(mm,np.load(path/'row19.npy')[(t-N)//2,0])
    high_pairs(path,t,out,mm,cls,tab)
    rows=[]
    for low in range(1,len(COST)+1):
        pair=(base+low*8444000*out+den-1)//den + b-100*low
        np.fill_diagonal(pair,0)
        rr=np.sort(np.partition(pair,-16)[:,-16:])[:,::-1].cumsum(1).max(0)
        rows.append((rr+np.arange(16))//np.arange(1,17))
    return np.array(rows)

def high_pairs(path,t,out,mm,cls,tab):
    # Verify every outside target for four selected row pairs and a maximum.
    p=prime()
    grid=np.arange(N,2*N,2)
    low=grid[(grid%3==cls)&(tab<32)]
    assert len(low)==(82864 if cls==1 else 82716)
    index=np.unravel_index(np.argmax(out/(mm[:,None]*mm[None,:])),out.shape)
    def ends(k):
        u=t[k]
        x=np.flatnonzero(p[:N//2]&p[u:u-N//2:-1])
        assert 2*len(x)==mm[k]
        return np.r_[x,u-x]
    for i,j in [index]+[(i,(i+127)%len(t)) for i in [0,113,len(t)//2,len(t)-1]]:
        x,y=ends(i),ends(j)
        sums=np.zeros(4*N,dtype=np.int64)
        for z in np.array_split(x,12):
            sums+=np.bincount((z[:,None]+y).ravel(),minlength=4*N)
        sums[2*np.intersect1d(x,y)]-=1
        assert sums[low].max()==out[i,j]
    print('checked all outside targets on five row pairs',cls,flush=True)

if __name__=="__main__":
    if not __debug__:raise RuntimeError('Assertions required')
    path=Path(sys.argv[1])
    tab=weights(path)
    if '--check' not in sys.argv:
        for cls in (1,2):
            np.save(path/f'outer{cls}_32.npy',search(path,cls,32,tab))
    ans=np.maximum(*(certify(path,32,c,tab) for c in (1,2)))
    assert np.all(ans<=np.asarray(COST))
    print('PASS',ans.tolist())
