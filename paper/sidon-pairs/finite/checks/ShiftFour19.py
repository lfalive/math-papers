"""One arbitrary mixed row after eighteen separated nonzero targets."""
from math import comb
from Rank19 import envelope
from Blend19 import cbrtfrac,ratio
from Pad19 import Bill,F,K,R,T,E,m,P,up,sqrt,step,piG,clip

def initial(l=18,trace=False):
    assert l==18
    # The costs use 12 triple and 18 quadruple directions instead of 48.
    k,g,off=F(474),F(89),F(512)
    cross=off+(k*k*g+g*g*k)/10**6
    d2=F(551)
    assert 8*601+28*cross<=36*d2
    q=F(30,4)
    par=(1,m,F('19.71')*3/8,sqrt(d2)*3/8,F(120),q,0,
         (clip(l-1)+clip(l))/2,F(3736)*9/64,F(4089,16))
    w=[F(1)]
    for d in range(l):
        if d:
            gamma=piG(min(d,16))
            cap=sqrt((gamma+(1-gamma)/d)*(F('.485')*(l-1)+clip(l-1)))+F('.485')/2
            v=step(w,d,10000,par,cap,F(10524,16))[0]
        else:v=1
        assert 0<v<P
        w.append(F(w[-1]*(P-v)//1,P))
        assert w[-1]>0
        if trace:print('red',d+1,int(w[-1]*P),v,flush=True)
    return w

class Last(Bill):
    def __init__(self,w,prev):
        self.w,self.prev=w,prev
        d=self.d=18
        self.M=m
        self.b=0
        self.c=1
        self.n2=comb(d,2)
        self.n3=comb(d,3)
        self.pi=F('.0361')
        self.s=3*d+2*d*self.pi
        self.y=2*d*(sqrt(F(1,4)+self.off(d-1))+sqrt(F(1,4)+self.off(1)))
        ev,dv,rv,pv=map(F,['7.392','91.5','14.34','52.95'])
        kc=F(10**6,4275)
        pc=F('69.12')
        gc=F('42.296')
        self.D2=(F('127.04')+2*dv)/3
        self.tr=(12*((2*rv+R)/3)+8*T)/20
        cross=cbrtfrac((kc*gc)**2*pv)
        self.V=kc*(self.tr/2+T/10)+F(2,5)*cross-self.tr**2
        e=(3*ev+E)/4
        self.H=kc*e/6+gc*T/12+3*ratio(pc,dv)*sqrt(K*T)/4
        assert 0<self.pi<F(1,2) and self.tr<kc/4
        self.planes=[]
        for i in range(115):
            t=F(11,10)**i/5000
            z=3*self.D2+t*self.H
            self.planes.append((up(z/(3+t)),up(3*z/(d*(2+t))),
                                up(3*z/(self.n2*(1+t))),up(z/(self.n3*t))))
        _,a=self.cap(F(1))
        W=K*(pv+pc)/2
        self.J=min(envelope(W,self.tr,F(2*a,P*d),q)
                   for q in (self.tr,F(16),F(15),F(14),F(13),F(12)) if q<=self.tr)
        assert 0<self.J<self.V

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    w=initial(trace=True)
    x=Last(w[-1],w[-2])
    ok,steps=x.budget(F(1),P*96//100)
    assert ok and w[-1]>F(11,1000)
    print('mixed',steps,'combined lower billionths',int(w[-1]*P/25))
