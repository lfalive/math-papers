"""The conditional probability bounds for 17 red, 1 mixed, and at most 1 blue.
External proof, see Phase19.md. Only integer and Fraction arithmetic here.
"""
from functools import cache
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from PhaseBounds import L,H,MIXED,WLOSS,ULOSS,BLOSS,VLOSS,verify_loss
from Pad19 import K,m,T,R,piG,clip,P,sqrt,step,up,a_limit
from Rank19 import BUDGET,envelope,KH
from Blend19 import gbar,cross3,cbrtfrac,blend
from Mixed17 import Last,al

PEAK=F('44.151')
EXC=K*PEAK*(K+PEAK)/10**6
PI=F('.0284')
AH=F(4412,4444)

def mean(d):
    v=piG(d)
    return sqrt((v+(1-v)/d)*(16*F('.485')+clip(16)))+F('.485')/2

def aggregates(d,i):
    t=F(i,d)
    z=[blend(a,b,t) for a,b in zip(L,H)]
    avgK=blend(K,KH,t)
    # Average of K_j P_k over distinct ordered old coordinates.
    diag=blend(K*L[2],KH*H[2],t)
    kp=(d*avgK*z[2]-diag)/(d-1) if d>1 else avgK*z[2]
    def pair(values):
        if d==1:return values[2*i]  # unused
        one=F(2*i*(d-i),d*(d-1))
        two=F(i*(i-1),d*(d-1))
        return (1-one-two)*values[0]+one*values[1]+two*values[2]
    return z,avgK,kp,pair

def cross(density,old,new):
    lam=F(6,5)
    return sqrt(density*T*(2*old+lam**3*new)/(3*lam))

def ordinary(d,i,x,amax):
    z,ka,kp,pair=aggregates(d,i)
    y=(L,H)[x]
    ki=(K,KH)[x]
    big=(i==d and x==1)
    a=AH if big else al
    mi=4444 if big else m
    t=F(i,d)
    gap=blend(WLOSS[x],WLOSS[x+1],t)
    W=((kp+ka*y[2])/2-ka*gap)/a**7
    q=(2*z[3]+y[3])/3
    assert ki>8*q/a**2
    U=cross3(d,ki,q,z[2]-pair(ULOSS))/a**4
    J=envelope(W,q/a**3,2*amax/d,q/a**3)

    E0=(3*z[0]+y[0])/4
    B=cross(ka,z[1]-pair(BLOSS),y[2]-VLOSS[x])
    p4=F(3,max(3,d-2))
    h=((6+2*p4)*ki*E0+30*gbar(d-2)*T)/144+3*B/4
    e=E0/a**4
    if big:
        # At least d+1 high rows even when some of the full 17 are low.
        e=min(e,F('9.457')*F(4444-2*d,4412)**4)
    ds=(2*z[1]+y[1])/3
    off=(2*z[5]+y[5])/3
    assert ds>=off+EXC
    dl=(8*ds+28*(off+EXC))/(36*a**6)

    cap=mean(d)
    limit=cap+2*PI
    if x and i:
        ch=F(BUDGET[17][i-1],1000)
        subset=ch if d==i else (i*ch+(d-i)*(mean(d-i)+2*PI))/d
        limit=min(limit,subset)
    cap=min(cap,limit)
    fac=F(mi,m)/a
    assert mi*a==mi-32
    params=(1,mi-32,e,sqrt(dl),ki/a,q/a**3,PI*fac,
            (clip(16)+clip(17))/2*fac,h/a**5,J)
    return params,cap*fac,U,limit*fac

def red():
    w={(0,0):F(1)}
    ratio={}
    @cache
    def drop(d,i,t):
        if t<=0:return F(1)
        return max(ratio[d,i,x]*drop(d-1,i-x,t-1)
                   for x in (0,1) if (d,i,x) in ratio)
    for dd in range(1,18):
        d=dd-1
        for ii in range(dd+1):
            wins=[]
            for x in (0,1):
                i=ii-x
                if (d,i) not in w:continue
                old=w[d,i]
                v=1
                if d:
                    u=[old*drop(d,i,min(d-j,3)) for j in range(d+1)]
                    amax=F(a_limit(d,old,u[-2]/old-1),P)
                    v=step(u,d,10000,*ordinary(d,i,x,amax))[0]
                assert 0<v<P
                ratio[dd,ii,x]=F(P,P-v)
                wins.append(F(old*(P-v)//1,P))
            w[dd,ii]=max(wins)
            assert w[dd,ii]>0
    return [(w[17,i],drop(17,i,1)) for i in range(18)]

class Mixed(Last):
    def __init__(self,w,rev,i,half):
        super().__init__(w,rev,F(17))
        d=self.d
        z,ka,kp,pair=aggregates(d,i)
        a,ce,cd,co,cp=half
        kc=F(10**6,a)
        gc=F('42.296')
        self.tr=(12*(2*z[6]+R)/3+8*T)/(20*al**2)
        self.W=(kp+ka*cp)/(2*al**4)
        shift=cbrtfrac((kc*gc)**2*z[2])
        self.V=kc*(self.tr/2+T/(10*al**2))+F(2,5)*shift/al**2-self.tr**2
        self.D2=(cd+2*co+2*(z[1]+2*z[5])+6*EXC)/(9*al**4)
        e=(3*z[0]+ce)/4
        h=cross(ka,z[1]-pair(BLOSS),cp)
        self.H=(kc*e/12+gc*T/6+3*h/4)/al**3
        self.planes=[]
        for j in range(115):
            u=F(11,10)**j/5000
            g=3*self.D2+u*self.H
            self.planes.append((up(g/(3+u)),up(3*g/(d*(2+u))),
                                up(3*g/(self.n2*(1+u))),up(g/(self.n3*u))))
        _,mass=self.cap(F(1))
        self.J=min(envelope(self.W,self.tr,F(2*mass,P*d),q)
                   for q in (self.tr,F(16),F(15),F(14),F(13),F(12)) if q<=self.tr)
        assert 0<self.J<self.V and 0<self.tr<kc/4

def verify():
    verify_loss()
    assert T==F('18.2') and R==H[6] and m==4222 and K==F(10**6,m)
    assert al==F(4190,m) and KH==F(10**6,4444)
    out=red()
    boxes=0
    for i,(w,rev) in enumerate(out):
        for half in MIXED:
            ok,b=Mixed(w,rev,i,half).budget(F(1),P-2500000)
            assert ok,(i,w,rev,half)
            boxes+=b
        print(i, int(w*P), up(rev),flush=True)
    least=min(w for w,_ in out)
    assert least>=F(8,1000)
    assert least*(F(1,400)-F(1,4275))>F(18,10**6)
    assert 3*35*34+4<m
    print("PASS: min red lower bound",int(least*P),"per billion, mixed boxes",boxes)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify()
