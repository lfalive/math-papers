"""Exact row inputs for PhaseRecursion.py. Read the input checks in Phase19.md.
Raw moments use millionths (cubic sums use trillionths). No NumPy needed
for the rational comparisons or recursion.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from itertools import combinations_with_replacement

# class, second moment / 10^8, P, D^2; 0=L, 1=H.
BINS = [(g,F(s),F(p),F(d)) for g,s,p,d in [
    (0,'46.42','54.64','95.51'), (1,'7.25','69.12','127.04'),
    (1,'8','65.56','119.34'), (1,'10.52','60.97','110.2')]]
# minimum half length, E, D^2, O, P
MIXED = [(a,F(b),F(c),F(d),F(e)) for a,b,c,d,e in [
    (4275,'7.501','89.65','78.64','50.65'),
    (4501,'9.313','124.94','115.17','67.64')]]
# In this order: E, D^2, P, Q, minimum length, O, R.
L = tuple(map(F,('8.036','95.51','54.64','11.8',4222,'87.24','14.625')))
H = tuple(map(F,('9.401','127.04','69.12','12.65',4444,'117.29','15.33')))
# Guaranteed subtractions, in the order LL, LH, HH. V only uses LL and HH.
WLOSS = tuple(map(F,('2.08','4.2','13.4')))
ULOSS = tuple(map(F,('1.7','3.5','11.3')))
BLOSS = tuple(map(F,('5.2','9','33.5')))
VLOSS = tuple(map(F,('1.79','11.6')))

def debit(m,v):
    # Exact choice of an integer window radius (optimality unnecessary).
    r = isqrt(400000000*v//m)
    q = m - v*10**8/r**2
    assert q>0
    return 4*10**12*q**3/(F(12,5)*r+2)**2

def verify_loss():
    T = F('18.2')
    u = 4444*T/10**6
    assert 9532**2*F('44.151')/10**6<4012
    assert F(4012,10**6)**2*H[2] < F('.11')**3
    for j,k in combinations_with_replacement(BINS,2):
        a,vj,pj,dj = j
        b,vk,pk,dk = k
        x,y = (L,H)[a],(L,H)[b]
        s = a+b
        i,h = (F('.031'),F('.025'))[a],(F('.031'),F('.025'))[b]
        r,t = (F('.216'),F('.081'))[a],(F('.216'),F('.081'))[b]
        pm = F(1,2)-2*i*h
        pv = ((F(1,2)+i)*vk+(F(1,2)+h)*vj+4*r*t)/4
        def gap(z):
            return (debit(pm-z,pv)+debit(1-z,4*vj+vk)+debit(1-z,vj+4*vk))/3
        p = (x[2]+y[2])/2
        assert (pj+pk)/2-gap(F('.11')) <= p-ULOSS[s]
        for m,n in [(4222,9532),(4444,7286)]:
            for length in range(m,n+1,25):
                cost = (pj+pk)/2-gap((length+24)*T/10**6)
                assert 0<cost and m*cost<=length*(p-WLOSS[s])
        assert (dj+dk)/2-debit(1-F(6,5)*u,vj+vk) <= (x[1]+y[1])/2-BLOSS[s]
        if j==k:
            assert pj-debit(pm-u,pv) <= x[2]-VLOSS[a]
    print('PASS: rational loss bounds')

def verify_rows(path):
    import numpy as np
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from Score19 import weights
    group = weights(path)
    row = np.load(path/'row19.npy')
    par = np.load(path/'parity19.npy')
    half = np.load(path/'half19.npy')
    phase = np.load(path/'phase19.npy')
    var = np.fromfile(path/'var19.bin','<i8').reshape(-1,2,3)
    n = 1<<19
    assert group.shape==(n//2,) and phase.shape==(n//2,4) and var.shape==(n//2,2,3)
    assert half.shape==(87381,5) and par.shape==(n//2,2,2)
    assert phase.dtype==np.uint32 and int(phase.max())<50000000
    counts=[0]*4
    mixed=[0]*2
    peaks=[0,0]
    for i,level in enumerate(group.tolist()):
        m,e,g,z,_ = map(int,row[i])
        (l0,c0),(l1,c1) = par[i].tolist()
        if (n+2*i)%3==0:
            assert level<0 and i%3==2
            full,e,g,z,_ = map(int,half[i//3])
            assert m==full and m%2==0 and e%6==z%8==0
            m//=2
            a = int(m>4500)
            mixed[a]+=1
            lo,ev,dv,ov,pv=MIXED[a]
            assert lo<=m<10000 and m==l0+l1
            assert 10**6*g <= F('42.296')*2*m**2
            e//=6
            z//=8
        else:
            assert level>=0
            a=int(level>=17)
            ev,dv,pv,q,lo,ov,_=(L,H)[a]
            assert lo<=m<=(9532,7286)[a] and m==l0+l1
            (a0,u0,v0),(a1,u1,v1)=var[i].tolist()
            assert a0+a1==m and u0+u1==0
            assert abs(2*a0-m)*1000<=2*m*(31,25)[a]
            assert abs(u0)<=6*m*(2160,810)[a]
            j=0 if not a else 1+int(v0+v1>725000000*36*m)+int(v0+v1>800000000*36*m)
            counts[j]+=1
            flag,v,pv,dv=BINS[j]
            assert a==flag and 0<v0+v1<=v*10**8*36*m
            p0,b0,p1,b1 = map(int,phase[i])
            raw = 2*(p0+p1)+b0+b1
            assert min(p0,b0)>0 and raw+6000<=6*10**6*q
            peaks[a]=max(peaks[a],raw)
        assert 10**6*e<=ev*m**4 and 10**12*z<=dv*m**6
        assert 10**12*(z-m**3)<=ov*m**6
        assert max(4*10**12*(c0+c1),5*10**11*z)<=pv*m**6
    assert counts==[158033,3004,4993,8733] and mixed==[10901,76480]
    print('PASS: red, mixed, phase numerators',counts,mixed,peaks)

if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError('Assertions required')
    verify_loss()
    if len(sys.argv)>1:verify_rows(Path(sys.argv[1]))
