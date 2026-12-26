"""Ranked 16-row input with three unrestricted multiples of 3. See Rank19.md."""
from Rank19 import HI,LO,KH,PR,DR,MH,red,envelope
from Blend19 import blend,cbrtfrac,ratio
from Pad19 import Bill,F,K,R,T,E,D,m,P,up,pair_coeff,comb,sqrt,forms

class Trial(Bill):
    def __init__(self,lo,w,prev):
        super().__init__(16,3)
        d=16
        self.w,self.prev=w,prev
        frac=F(lo,16)
        ev,dv,rv,pv=[blend(v,b,frac) for v,b in zip(HI,LO)]
        peak=blend(KH,K,frac)
        al=self.al
        self.s-=2*d*self.pi
        self.pi=F('.0361')/al
        self.s+=2*d*self.pi
        kc=F(10**6,4275)
        self.D2=(DR+2*dv)/(3*al**4)
        self.Dmulti=sqrt((2*DR+dv)/3)
        self.tr=(12*((2*rv+R)/3)+8*T)/(20*al**2)
        # Ordered sampling without replacement. The mixed row is never trimmed.
        crossold=(16*peak*pv-blend(KH*PR,K*LO[3],frac))/15
        self.W=(crossold+peak*PR)/(2*al**4)
        cross=cbrtfrac((kc*F('42.296'))**2*pv)
        self.V=kc*(self.tr/2+T/(10*al**2))+F(2,5)*cross/al**2-self.tr**2
        e=(3*ev+E)/4
        self.H=(kc*e/6+F('42.296')*T/12+3*ratio(PR,dv)*sqrt(peak*T)/4)/al**3
        assert 0<self.pi<F(1,2) and self.tr<kc/4
        self.planes=[]
        for i in range(115):
            t=F(11,10)**i/5000
            z=3*self.D2+t*self.H
            self.planes.append((up(z/(3+t)),up(3*z/(d*(2+t))),
                                up(3*z/(self.n2*(1+t))),up(z/(self.n3*t))))
    def budget(self,s,lim,verbose=False):
        _,a=self.cap(s)
        self.J=min(envelope(self.W,self.tr,F(2*a,P*self.d),q)
                   for q in (self.tr,F(16),F(15),F(14),F(13),F(12)) if q<=self.tr)
        assert 0<self.J<self.V
        return super().budget(s,lim,verbose)
    def pairs(self):
        v,a=self.cap(F(1))
        u=F(a,P)
        n=self.n2
        al=self.al
        q2=20*n*self.Dmulti/al*sqrt(1+2*u/self.d+(F(v,P)-u)/n)/10**6
        q1=14*self.d*((12*R+2*T)/(14*al)+sqrt(u*F(610)/(2*al*self.d)))/10**6
        x,y,z=pair_coeff((self.d,self.b,self.c),2,2)
        assert z==0
        q0=(x+y)/m
        t1=18*self.d*D/al*sqrt(1+u/self.d)/10**6
        t0=12*R/10**6
        return ((q2+q1+q0)*comb(self.c,2),(t1+t0)*comb(self.c,3),F(0))

def verify(lo):
    w,rev=red(16,lo)
    x=Trial(lo,w,w*rev)
    ok=x.prove(F('.575'),F('.0001'))
    print('mixed',lo,int(w*P),up(w*rev),ok,flush=True)
    return ok

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    from concurrent.futures import ProcessPoolExecutor
    assert forms((0,2,2))==(14,12*R+2*T) and forms((2,2,2))==(12,12*R)
    with ProcessPoolExecutor(1) as pool:
        assert all(pool.map(verify,range(17)))
