"""Verify the joint two-row mean for any l <= 19, for rows of score >=17/64.
Read the triangular arrays from RankLists19 and check the remaining incidences.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
import torch
from Rank19 import BUDGET
from RankLists19 import N,FLOOR,LENGTH,prime,weights,audit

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

def certify(path,cls):
    grid=np.arange(N,2*N,2)
    tab=weights(path)
    ar=np.load(path/f'rank19_{cls}.npz')
    t,m,cut,lst=(ar[k] for k in ('t','m','cut','table'))
    mask=(grid%3==cls)&(tab>=17)
    assert np.array_equal(t,grid[mask])
    assert np.array_equal(m,np.load(path/'row19.npy')[:,0][mask])
    assert 4444<=m.min()<=m.max()<10000
    audit(t,m,grid[grid%3==cls],lst,cut)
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
    for l in (16,17,18,19):
        a=np.zeros((n,n),np.int32)
        for j in range(1,n):
            sl=slice(j*(j-1)//2,j*(j+1)//2)
            den=m[j]*m[:j]
            assert np.array_equal(cut[sl],FLOOR*den//4222000)
            total=base[j,:j]+np.maximum(lst[sl,:l-2],cut[sl,None]).sum(1,dtype=np.int64)
            a[j,:j]=a[:j,j]=(4222000*total+den-1)//den
        u=np.sort(np.partition(a,1-l)[:,1-l:])[:,::-1].cumsum(1)
        i,j=np.unravel_index(a.argmax(),a.shape)
        check(i,j)
        bounds=(u.max(0)+np.arange(l-1))//np.arange(1,l)
        if l in BUDGET:assert np.all(bounds<=BUDGET[l])
        print('mean',cls,l,'max pair',t[i],t[j],bounds.tolist(),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    path=Path(sys.argv[1])
    from LineTrim19 import trim,ge
    tab=weights(path)
    if '--reuse-trim' in sys.argv:
        table=np.load(path/'trim17.npy')
    else:
        ge.initialize()
        table=trim(path,tab,17)
        np.save(path/'trim17.npy',table)
    assert np.array_equal(table[:,0],np.load(path/'row19.npy')[tab>=17,0])
    assert len(table)==16730 and np.all(table[:,2]<=9457000) and np.all(table[:,3]<=129)
    print('trim',table.max(0),flush=True)
    for r in (1,2):certify(path,r)
