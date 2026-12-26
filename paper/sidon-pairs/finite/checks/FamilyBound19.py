"""Integer verification of the band-19 restricted family. Run after Family19.py
and SmallRows.py. Arrays must come from those programs without modification.
"""
from pathlib import Path
from math import comb
import sys,numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from Palette import extend,F,sqrt,step,P
from Family19 import prime,N

M=6904
BETA,GAMMA,PI,DELTA=map(F,['.464','.377','.0464','.0868'])
FULL=tuple(map(F,['7.707','8.462','12.23','10.06','25.42']))
HIGH=tuple(map(F,['6.651','7.424','11.28','9.47','25.14']))

def inputs(path,table):
    a=np.load(path/'row19.npy')
    b=np.load(path/'moment19.npy')
    with np.load(table) as f:
        assert list(f['parameters'])==[35,1,1]
        data=f['data']
    assert a.shape==b.shape==(N//2,5)
    s=[t for t in range(N,2*N,2) if t%35==0 and t%3]
    assert sorted(data[:,0].tolist())==s and len(s)==4993
    # Same weight numerator and transform bounds as the full small-band run.
    assert 3*F('.056')**2*F('3.1')*1870/512<=F('.11')
    assert 3*F('.067')**2*F('4.4')<=F('.06')
    for row in data:
        t,m,diag,off,gamma,pi=map(int,row)
        assert m>=M and 0<off<=diag<=m
        assert F(M*diag,m*m)<=BETA and F(M*off,m*m)<=DELTA
        assert 0<gamma<=GAMMA*10**6 and 0<pi<=PI*10**6
        u=(t-N)//2
        mi,e,z,d,_=map(int,a[u])
        mj,w,_,v,r=map(int,b[u])
        assert mi==mj==m
        E,D,T,R,G=HIGH if 8*t>=9*N else FULL
        assert F(10**6*e,m**4)<=E and F(10**12*d,m**6)<=D*D
        assert F(10**6*z,m*m)<=G
        assert F(10**6*w,512*(2*N)*m**3)+F('.11')<=R
        assert F(10**6*max(v,2*r),(2*N)*m**3)+F('.06')<=T
    return s

def first(n,bounds=FULL,reserve=False,gram=None):
    E,D,T,R,G=bounds
    if gram is None:gram=(M,BETA,GAMMA,PI,lambda l:DELTA*l*(l-1))
    m,beta,gamma,pi,X=gram
    K=F(10**6,m)
    H=(2*K*E+7*G*T)/36+3*D*sqrt(K*T)/4
    J=F(1)
    while (J/6)**3 < (K*D*D/16)**2:J+=1
    data=(n,m,E,D,K,R,pi,(X(n)+X(n-1))/2,H,J)
    w=[F(1)]
    assert K>2*max(R,T) and 0<pi<F(1,2)
    for d in range(n-int(reserve)):
        cap=None
        if d:
            cap=sqrt((gamma+(1-gamma)/d)*((n-1)*beta+X(n-1)))+beta/2
        cost,_=step(w,d,25000,data,cap)
        if reserve:cost+=(2*P+m-1)//m
        w.append(F(w[-1]*(P-cost)//1,P))
        assert w[-1]>0,(n,d)
    return w[-1],w[-2]

def certify():
    for a in range(15,19):
        base=first(a)
        for b in range(min(a-15,19-a)+1):
            c=19-a-b
            old=[a,0,0]
            w=base[0]
            for i in [2]*c+[1]*b:
                bill=extend((a,b,c),tuple(old),i,w,base)
                w=F(w*(1-F(bill,10**6*P))*P//1,P)
                assert w>0
                old[i]+=1
            print(a,b,c,int(w*P))
            assert int(w*P)>=377485
    x=first(19,HIGH)[0]
    y=first(19,FULL,True)[0]
    print('19 upper, reserved',int(x*P),int(y*P))
    assert int(x*P)>=979218 and y>0

def five(path):
    from SmallInputs import offdiag
    a=np.load(path/'row19.npy')
    b=np.load(path/'moment19.npy')
    bounds=tuple(map(F,['8.065','9.094','13.88','11.56','31.85']))
    E,D,T,R,G=bounds
    m=5668
    size=0
    for t in range(N,2*N,2):
        if t%3==0 or t%5:continue
        size+=1
        u=(t-N)//2
        L,e,z,d,_=map(int,a[u])
        L1,w,_,v,r=map(int,b[u])
        assert L==L1 and m<=L
        assert F(10**6*e,L**4)<=E and F(10**12*d,L**6)<=D*D
        assert F(10**6*z,L*L)<=G
        assert F(10**6*w,512*(2*N)*L**3)+F('.11')<=R
        assert F(10**6*max(v,2*r),(2*N)*L**3)+F('.06')<=T
    assert size==34953
    scale=F(m,4222)
    gram=(m,F('.485')*scale,F('.378')*scale,F('.1463')*scale,lambda l:offdiag(19,l)*scale)
    for a,b,c in ((15,0,4),(16,1,2),(17,2,0)):
        base=first(a,bounds,False,gram)
        old=[a,0,0]
        w=base[0]
        for i in [2]*c+[1]*b:
            bill=extend((a,b,c),tuple(old),i,w,base)
            w=F(w*(1-F(bill,10**6*P))*P//1,P)
            assert w>0
            old[i]+=1
        assert int(w*P)=={15:2593278,16:5849486,17:4666622}[a]
        print('5',a,b,c,int(w*P))

def density(s):
    p=prime()
    for j in (1,2):
        S=[t for t in s if t%3==j]
        R=[t for t in S if not p[t-3]]
        U=[t for t in R if 8*t>=9*N]
        assert all(2*(t-3)>=2*N for t in S)
        prop=1-F(comb(len(R),19)-comb(len(U),19),comb(len(S),19))
        print(j,len(S),len(R),len(U),float(prop))
        assert prop>(F('.9992') if j==1 else F('.9995'))

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    s=inputs(Path(sys.argv[1]),Path(sys.argv[2]))
    certify()
    density(s)
    five(Path(sys.argv[1]))
