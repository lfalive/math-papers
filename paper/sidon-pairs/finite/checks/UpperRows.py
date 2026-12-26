"""Integer transform for the small endpoints of separated rows, bands 16 to 18.
Requires row{k}.npy from SmallRows.py in directory."""
from pathlib import Path
import sys,numpy as np,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import SmallRows as s
from scipy.fft import rfft
N=1<<20
def low(pr,j):
    b=n//4
    return np.flatnonzero(pr[:b]&pr[j-1:j-1-b:-1])
def oriented(path,save):
    pr=s.ge.primebits(n);pr[1]=0
    orig=s.points
    s.points=low
    c=s.suggest(pr)
    s.points=orig
    print('max weight',k,int(c.max()),flush=True)
    assert int(c.max())<=2600
    a=np.load(path/f'row{k}.npy')
    assert a.shape==(n//2,5)
    rows=np.arange(3*n//4,n)
    src=s.tilt.source
    def half(tw,n):
        z=src(tw,n)
        h=b'if(other<BOUND) q+=pr[other]&pr[j-1-other];'
        assert z.count(h)==1
        return z.replace(h,b'(void)other;')
    s.tilt.source=half
    run=s.tilt.Tilt(pr,c,32)
    s.tilt.source=src
    tab=np.empty((len(rows),5),np.uint64)
    st=time.perf_counter()
    for t in range(0,len(rows),32):
        js=rows[t:t+32]
        arr=run.run(js,a[js-n//2,0]//2,True,small_endpoints=True)
        tab[t:t+32]=arr
        if t%16384==0 or t+32>=len(rows):
            for r in [0,-1]:
                x=low(pr,int(js[r]))
                f=abs(rfft(np.bincount(x,minlength=N)))**3
                f=np.r_[f[:-1],f[-1:0:-1]]
                m,z,_,q,h=map(int,arr[r])
                assert m==len(x)
                assert abs(z/(f@c)-1)<.00005
                assert max(abs(q/f.sum()-1),abs(h/f[::2].sum()-1))<.00005
            print(t,len(rows),round(time.perf_counter()-st,2),flush=True)
    run.stop()
    np.save(save,tab)
    m,z,_,q,h=tab.T.astype(float)
    print("moments",len(rows),m.min(),(z*1e6/(N*512*m**3)).max(),(np.maximum(q,2*h)*1e6/(N*m**3)).max())
def lowdiff(path,save):
    from scipy.fft import irfft
    ge=s.ge
    pr=ge.primebits(n);pr[1]=0
    rows=np.arange(3*n//4,n)
    a=np.load(path/f'row{k}.npy')
    assert a.shape==(n//2,5)
    src=ge.source
    def select(N,b):
        z=src(N,b)
        return (z.replace(b'if constexpr (NN==4*BOUND)y=value*x;',b'if ((tid%NN)+BOUND>=js[row] && (tid%NN)+1<js[row]+BOUND) y=value*x;')
                 .replace(b'NN==4*BOUND && ac>bound',b'(tid%NN)+BOUND>=js[row] && (tid%NN)+1<js[row]+BOUND && ac>bound')
                 .replace(b'7690000',b'4222000').replace(b'L(134)',b'L(135)'))
    ge.source=select
    run=ge.Run(N,n//4,48,pr)
    ge.source=src
    tab=np.empty((len(rows),2),np.uint64)
    st=time.perf_counter()
    for t in range(0,len(rows),48):
        js=rows[t:t+48]
        arr=np.stack(run.run(js),axis=1)
        assert np.array_equal(arr[:,:3],a[js-n//2,:3])
        tab[t:t+48]=arr[:,[3,4]]
        if t%12288==0 or t+48>=len(rows):
            for r in [0,-1]:
                x=low(pr,int(js[r]))
                f=np.rint(irfft(abs(rfft(np.bincount(x,minlength=n//2)))**2)).astype(np.int64)
                y,z=map(int,arr[r,3:])
                assert y==8*int((f*f)@f)
                f[0]=0
                assert z==4*int(np.maximum(0,2111000*f-135*len(x)**2).sum())
            print(t,len(rows),round(time.perf_counter()-st,2),flush=True)
    run.stop()
    np.save(save,tab)
    m=a[rows-n//2,0].astype(float)
    print("diff",len(rows),m.min(),np.sqrt(8*tab[:,0]/m**6).max()*1e6,(tab[:,1]/m**2).max())


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    path=Path(sys.argv[1])
    s.ge.initialize()
    for k in (16,17,18):
        n=1<<k
        oriented(path,path/f'orient{k}.npy')
        lowdiff(path,path/f'orientdiff{k}.npy')
