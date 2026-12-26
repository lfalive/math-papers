"""Band 19, 15 high rows, one lower row and three arbitrary mixed rows."""
from Blend19 import blend,cbrtfrac
from Blend19 import ratio
from Pad19 import Bill,F,K,R,T,E,D,m,P,up,pair_coeff,comb,sqrt,forms
class Three(Bill):
    def __init__(self,w,rev,lo):
        super().__init__(16,3)
        d=16
        self.w=w
        self.prev=self.w*rev
        u=F(d-lo+F(31*lo,64),d)
        ka=F(d-lo,d)*F(10**6,4510)+F(lo,d)*K
        al=self.al
        kc=F(10**6,4275)
        self.M=4275
        self.J=6*cbrtfrac((ka*F('69.12')/16)**2)/al**3
        self.s-=2*d*self.pi
        self.pi=F('.0361')*F(4275,4222)/al
        self.s+=2*d*self.pi
        self.D2=((F('127.04')+2*((d-lo)*129*F(4480+2*lo,4480)**6+lo*blend(85,'127.04',F(31,64))/al**6)/d)/3)
        self.Dmulti=sqrt((F('254.08')+blend(85,'127.04',u))/3)
        self.tr=(12*((2*blend('14.39','15.33',u)+R)/3)+8*T)/(20*al**2)
        # 4 doubled C terms, 16 doubled A terms in pairs of distinct shifts.
        # doubled C terms use at most T; diagonal total is half all plus 2T
        old=blend(50,'69.12',u)
        cross=cbrtfrac((kc*F('42.296'))**2*old)
        self.V=kc*(self.tr/2+T/(10*al**2))+F(2,5)*cross/al**2-self.tr**2
        e=(3*blend('7.58','9.401',u)+E)/4
        self.H=(kc*e/6+F('42.296')*T/12+3*ratio(F('69.12'),blend(85,'127.04',u))*sqrt(ka*T)/4)/al**3
        assert 0<self.pi<F(1,2) and self.tr<kc/4 and 0<self.J<self.V
        self.planes=[]
        for i in range(115):
            t=F(11,10)**i/5000
            z=3*self.D2+t*self.H
            self.planes.append((up(z/(3+t)),up(3*z/(d*(2+t))),
                                up(3*z/(self.n2*(1+t))),up(z/(self.n3*t))))
    def off(self,k):return super().off(k)*F(4275**2,4222*4192)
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
        b2=(q2+q1+q0)*comb(self.c,2)
        b3=(t1+t0)*comb(self.c,3)
        b4=18*E/10**6*comb(self.c,4)
        return (b2,b3,b4)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    from Bridge19 import model
    w,rev=model(16,1)
    assert w>=F(49747240,P) and rev<=F(P,354515062)
    w,rev=F(49747240,P),F(P,354515062)
    assert Three(w,rev,1).prove(F('.579'),F('.0001'))
