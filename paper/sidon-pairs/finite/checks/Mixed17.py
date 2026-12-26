"""Extend 17 equal residue rows by one multiple of three and then one opposite residue."""
from fractions import Fraction as F
from math import comb
from Rank19 import envelope
from Blend19 import blend,cross3,cross4,cbrtfrac,ratio
from Pad19 import Bill,m,K,T,R,E,P,sqrt,piG,clip,step,up,a_limit

TOP=tuple(map(F,['9.401','127.04','117.29','69.12','15.33','14.40']))
BASE=tuple(map(F,['7.4','84','74','48','13.8','12.8']))
al=F(m-32,m)
def bounds(t):
    return [blend(a,b,t) for a,b in zip(BASE,TOP)]

def charge(d,limit,pick,w,rat,eps,threshold=F(1)):
    # x is an old-only bound, y the possible increment, z the residual average when y is spent.
    x=min(F(1),limit/d)
    y=min(F(1),min(threshold,limit/(d+1)) if pick else limit)
    z=min(x,(limit-y)/d)
    assert 0<=z<=x<=1 and 0<=y<=1
    s3=(2*z+y)/3 if d>=2 else (2*x+y)/3
    s4=(3*z+y)/4 if d>=3 else (3*x+y)/4
    sx=(z+y)/2
    lc=bounds(s3)
    q=lc[5]
    W=K*bounds(sx)[3]/al**7
    V=cross3(d,K,q,bounds(x)[3])
    e=bounds(s4)[0]
    H=cross4(d,K,K,e,bounds(x)[1],bounds(y)[3])
    peak=F('44.151')
    exc=(K*K*peak+K*peak**2)/10**6
    D2=min(lc[1],(8*lc[1]+28*(lc[2]+exc))/36)
    u=F(a_limit(d,w,rat[-2]/rat[-1]-1),P)
    J=envelope(W,q/al**3,2*u/d,q/al**3)
    assert K>8*q/al**2
    cap=sqrt((piG(d)+(1-piG(d))/d)*(16*F('.485')+clip(16)))+F('.485')/2
    vals=(1,m-32,e/al**4,sqrt(D2)/al**3,K/al,q/al**3,F('.0284')/al,(clip(16)+clip(17))/(2*al),H/al**5,J)
    return step([r*w/rat[-1] for r in rat],d,eps,vals,cap/al,V/al**4)[0]

def start(limit,eps=10000,verbose=False):
    rat=[F(1),F(P-1,P)]
    w=rat[-1]
    for d in range(1,17):
        a=charge(d,limit,True,w,rat,eps)
        b=charge(d,limit,False,w,rat,eps)
        assert max(a,b)<P
        rat.append(rat[-1]*(1-F(b,P)))
        w=F(w*(P-a)//1,P)
        assert w>0
        if verbose:print(d+1,int(w*P),a,b)
    return w,rat[-2]/rat[-1]

class Last(Bill):
    def __init__(self,w,rev,limit):
        self.w,self.prev=w,w*rev
        d=self.d=17
        self.al=al
        self.M=m-32
        self.b=0
        self.c=1
        self.n2=comb(d,2)
        self.n3=comb(d,3)
        self.pi=F('.0361')/al
        self.s=3*d+2*d*self.pi
        self.y=2*d*(sqrt(F(1,4)+self.off(d-1))+F(1,2))
        ev,dv,_,pv,rv,_=bounds(limit/d)
        kc=F(10**6,4275)
        self.D2=(TOP[1]+2*dv)/(3*al**4)
        self.tr=(12*((2*rv+R)/3)+8*T)/(20*al**2)
        self.W=K*(pv+TOP[3])/(2*al**4)
        cross=cbrtfrac((kc*F('42.296'))**2*pv)
        self.V=kc*(self.tr/2+T/(10*al**2))+F(2,5)*cross/al**2-self.tr**2
        e=(3*ev+E)/4
        self.H=(kc*e/6+F('42.296')*T/12+3*ratio(TOP[3],dv)*sqrt(K*T)/4)/al**3
        self.planes=[]
        for i in range(115):
            t=F(11,10)**i/5000
            z=3*self.D2+t*self.H
            self.planes.append((up(z/(3+t)),up(3*z/(d*(2+t))),
                                up(3*z/(self.n2*(1+t))),up(z/(self.n3*t))))
        _,a=self.cap(F(1))
        self.J=min(envelope(self.W,self.tr,F(2*a,P*d),q)
                   for q in (self.tr,F(16),F(15),F(14),F(13),F(12)) if q<=self.tr)
        assert 0<self.J<self.V and 0<self.tr<kc/4

LIMIT=F(83,16)

def verify():
    assert K==F(10**6,4222) and E==TOP[0] and R==TOP[4]
    for ev,d2,off,pv,rv,cos in (BASE,TOP):
        assert d2>=off and 2*pv>=d2 and cos<=rv
    w,rev=start(LIMIT,10000,True)
    assert w>=F(7720389,P) and rev<=F(8967,1000)
    # Bound the union of collisions with the single mixed row.
    last=Last(w,rev,LIMIT)
    ok,steps=last.budget(F(1),P-2500000)
    assert ok
    # Avoid the specific blue endpoint which would occupy the future goal.
    residual=F(25,10000)-F(1,4275)
    assert residual>0 and w*residual>F(17,10**6)
    # One blue endpoint plus a final pair. Avoid 3 forbidden differences
    # for each nonzero ordered red difference, and four exceptional choices.
    assert 3*35*34+4<m
    print('red',w,'deletion ratio',rev,'boxes',steps,'mixed margin',residual)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify()
