"""Complement for (16,0,3): every A row has score >= 1/2."""
from Blend19 import cbrtfrac
from Pad19 import Bill,F,E,D,R,T,P,m,up,pair_coeff,comb,sqrt
from Line19 import verify,c1,c2
class Three(Bill):
    def __init__(self):
        super().__init__(16,3)
        d=16
        self.w,self.prev=verify([x-100 for x in c1],[x-100 for x in c2],l=16)
        al=self.al=F(4480,4510)
        self.M=4275
        K=F(10**6,4275)
        KA=F(10**6,4510)
        self.J=6*cbrtfrac((KA*F('69.12')/16)**2)/al**3
        self.s-=2*d*self.pi
        self.pi=F('.0361')*F(4275,4222)/al
        self.s+=2*d*self.pi
        self.D2=((F('127.04')+2*129)/3)
        self.Dmulti=sqrt(F('127.04'))
        self.tr=(12*R+8*T)/(20*al**2)
        # 4 doubled C terms, 16 doubled A terms in pairs of distinct shifts.
        # doubled C terms use at most T; diagonal total is half all plus 2T
        old=F('69.12')
        cross=cbrtfrac((K*F('42.296'))**2*old)
        self.V=K*(self.tr/2+T/(10*al**2))+F(2,5)*cross/al**2-self.tr**2
        e=E
        self.H=(K*e/6+F('42.296')*T/12+3*sqrt(F('127.04')*KA*T)/4)/al**3
        assert self.tr<K/4 and 0<self.J<self.V and 0<self.pi<F(1,2)
        assert F(584,6)**3>=(KA*F('69.12')/16)**2
        self.planes=[]
        for i in range(115):
            t=F(11,10)**i/5000
            z=3*self.D2+t*self.H
            self.planes.append((up(z/(3+t)),up(3*z/(d*(2+t))),
                                up(3*z/(self.n2*(1+t))),up(z/(self.n3*t))))
    def off(self,k):
        return super().off(k)*F(4275**2,4222*4480)
    def pairs(self):
        v,a=self.cap(F(1))
        u=F(a,P)
        n=self.n2
        al=self.al
        q2=20*n*self.Dmulti/al*sqrt(1+2*u/self.d+(F(v,P)-u)/n)/10**6
        q1=14*self.d*((12*R+2*T)/(14*al)+sqrt(u*F(584)/(2*al*self.d)))/10**6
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
    assert Three().prove(F('.579'),F('.001'))
