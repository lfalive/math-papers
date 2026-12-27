"""Small endpoint rows for the last 96 even targets of band 18.
Python 3 and NumPy, with assertions on. See Window18.md.
"""
import math
import numpy as np

N = 1 << 18
L = 1 << 17
H = 96


def rows():
    p = np.ones(2*N, dtype=bool)
    p[:2] = False
    for q in range(2,math.isqrt(2*N)+1):
        if p[q]:
            p[q*q::q] = False
    p[2:4] = False
    low = np.flatnonzero(p[:N//2])
    return [low[p[t-low]]//2 for t in range(2*N-2*H,2*N,2)]


def integer_rows(table):
    def diff(x):
        d = N//4
        return np.bincount((d+x[:,None]-x[None,:]).ravel(),minlength=2*d)
    def cube_sum(a):
        return int((a*a)@a)
    for x in table:
        m = len(x)
        assert 1205 <= m < 5000
        a = diff(x)
        assert a[N//4]==m and a.sum()==m*m
        assert int(a@a)*10**8 <= 3901*m**4
        assert cube_sum(a)*10**12 <= 2504*m**6
        a[N//4] = 0
        assert cube_sum(a)*10**12 <= 1971*m**6
        assert int(a.max())*10**6 <= 148*m**2
        h = sum(cube_sum(diff(x[x%2==e])) for e in (0,1))
        assert 4*h*10**12 <= 1557*m**6


def roots():
    # Same downward half-angle construction as Phase19, now fifteen steps.
    scale = 1 << 120
    a,b = 0,scale
    for _ in range(15):
        a = math.isqrt((scale+a)*(scale//2))
        b = b*scale//(2*a)
    x,y = scale,0
    result = np.empty(L,dtype=np.complex128)
    for j in range(L):
        result[j] = complex((x+(1<<70))>>71,(y+(1<<70))>>71)
        x,y = (x*a-y*b)>>120,(x*b+y*a)>>120
    assert abs(x-scale)+abs(y) < 1<<50
    return result/(1<<49)


def transform(z,order,w):
    # Positive-sign transform, decimation in time with bit-reversed input.
    a = z[:,order].copy()
    m = 1
    while m < L:
        v = a.reshape(-1,2,m)
        u = w[:L//2:L//(2*m)]
        e,f = v[:,0],v[:,1]
        p = f.real*u.real - f.imag*u.imag
        q = f.real*u.imag + f.imag*u.real
        f.real[:] = e.real-p
        f.imag[:] = e.imag-q
        e.real[:] += p
        e.imag[:] += q
        m *= 2
    return a


def phase(table):
    order = np.array([int(f'{i:017b}'[::-1],2) for i in range(L)])
    w = roots()
    h = np.arange(L//2+1)
    dbl = np.minimum(2*h,L-2*h)
    sample = table
    def spectrum(x):
        return np.abs(np.fft.rfft(np.bincount(x,minlength=L))/len(x))**3
    # Weights are free choices. Only the range, denominator and symmetry matter.
    a = sum(map(spectrum,sample))/len(sample)+1e-5
    c = np.rint(np.clip(np.cbrt(a[dbl]/a),.25,4)*4096).astype(np.uint16)
    assert 1024 <= c.min() <= c.max() <= 16384
    u = c.astype(np.float64)/4096
    t = np.r_[u,u[-2:0:-1]]
    assert np.array_equal(t,t[(-np.arange(L))%L])
    checks = set(np.linspace(0,H-1,24,dtype=int))
    best = 0
    for pos in range(0,H,8):
        z = np.zeros((8,L),np.complex128)
        for i,x in enumerate(table[pos:pos+8]):
            z[i,x] = 1/len(x)
        a = transform(z,order,w)
        f2 = a.real*a.real+a.imag*a.imag
        f3 = f2*np.sqrt(f2)
        z.real[:] = f3*t
        z.imag[:] = f3[:,(2*np.arange(L))%L]/(t*t)
        a = transform(z,order,w)/L
        for i in range(8):
            p,b = a[i].real,a[i].imag
            v = [max(0.,p[0]),max(0.,b[0]),max(0.,p[1:H].max()),max(0.,b[1:H].max())]
            if pos+i in checks:
                s = spectrum(table[pos+i])
                y = np.fft.irfft(s*u)
                z1 = np.fft.irfft(s[dbl]/(u*u))
                assert max(np.max(np.abs(p-y)),np.max(np.abs(b-z1)))<1e-12
            assert np.isfinite(v).all()
            best = max(best,sum(a0*math.ceil(b0*10**12) for a0,b0 in zip((2,1,2,1),v)))
    print('phase',best,flush=True)
    assert best+6000 <= 511*6*10**5



def gram(z):
    # Integer dot products of columns with entries 0,1,2,3.
    bits = (np.packbits(q,axis=1) for q in (z&1,z>>1))
    lo,hi = ([int.from_bytes(row,'little') for row in q] for q in bits)
    c = np.empty((len(z),len(z)),dtype=np.int64)
    for i,(u,v) in enumerate(zip(lo,hi)):
        for j in range(i+1):
            a,b = lo[j],hi[j]
            c[i,j] = c[j,i] = ((u&a).bit_count()+2*(u&b).bit_count()+
                               2*(v&a).bit_count()+4*(v&b).bit_count())
    return c


def pairs(rows):
    # Compressed small endpoints. All target differences use the same step two.
    table = np.zeros((H,N//4+2*H),dtype=np.uint8)
    for i,x in enumerate(rows):
        table[i,H+x] = 1
    p = 16
    raw = np.zeros((2,H,H),dtype=np.int64)
    for i in range(H):
        for j in range(H):
            if i==j:
                continue
            # Mandatory column and distinct representatives of the other columns.
            s = np.arange(H)
            rev = i+j-s
            s = s[(s!=i)&(s!=j)&~((rev>=0)&(rev<=s))]
            y = H+rows[j]
            z = table[i,y[None,:]+s[:,None]-j]+table[i,y[None,:]+i-s[:,None]]
            base = table[i,y+i-j]+table[i,y]
            if (i-j)%2==0:
                base += table[i,y+(i-j)//2]
            z = np.vstack([base,z])
            one = z.sum(1).astype(np.int64)
            c = gram(z)
            raw[0,i,j] = one[0]+np.sort(one[1:])[-p:].sum()
            cross = c[1:,1:].copy()
            np.fill_diagonal(cross,0)
            q = np.diag(c)[1:]+2*c[0,1:]+np.sort(cross,axis=1)[:,-p+1:].sum(1)
            raw[1,i,j] = c[0,0]+np.sort(q)[-p:].sum()
        if i%16==0:
            print('row',i,flush=True)
    size = np.array(list(map(len,rows)),np.int64)
    assert int(raw.max()) < (3+2*p)**2 * 5000
    for a,den in enumerate((4*size[:,None]*size[None,:],16*size[:,None]**2*size[None,:])):
        values = (raw[a]*2328**(a+1)*1000+den-1)//den
        assert not values.diagonal().any()
        cap = np.sort(values,axis=1)[:,-17:].sum(1).max()
        print('moments',a,int(values.max()),int((cap+16)//17),flush=True)
        assert cap <= 17*(1218,2030)[a]
        if a==0:
            assert values.max() <= 1322


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    data = rows()
    assert len(data)==H
    integer_rows(data)
    print('PASS integers',H,flush=True)
    phase(data)
    pairs(data)
    print('PASS terminal 18',H)
