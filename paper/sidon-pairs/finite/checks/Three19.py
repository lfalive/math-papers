"""Band 19, 16 red rows with score sum <= 6.5 and three arbitrary mixed rows."""
from Blend19 import blend,cbrtfrac,bounds,ratio
from Pad19 import Bill,F,K,R,T,E,D,m,P,up,pair_coeff,comb,sqrt,forms
class Three(Bill):
    def __init__(self):
        L=F("6.5")
        super().__init__(16,3)
        d=16
        self.w,rev=bounds(16,L)
        self.prev=self.w*rev
        u=F(L,16)
        al=self.al
        self.J=6*cbrtfrac((K*(blend(50,'69.12',u)+F('69.12'))/32)**2)/al**3
        self.s-=2*d*self.pi
        self.pi=F('.0361')/al
        self.s+=2*d*self.pi
        self.D2=((F('127.04')+2*blend(85,'127.04',u))/3)/al**4
        self.Dmulti=sqrt((F('254.08')+blend(85,'127.04',u))/3)
        self.tr=(12*((2*blend('14.39','15.33',u)+R)/3)+8*T)/(20*al**2)
        # 4 doubled C terms, 16 doubled A terms in pairs of distinct shifts.
        # doubled C terms use at most T; diagonal total is half all plus 2T
        old=blend(50,'69.12',u)
        cross=cbrtfrac((K*F('42.296'))**2*old)
        self.V=K*(self.tr/2+T/(10*al**2))+F(2,5)*cross/al**2-self.tr**2
        e=(3*blend('7.58','9.401',u)+E)/4
        self.H=(K*e/6+F('42.296')*T/12+3*ratio(F('69.12'),blend(85,'127.04',u))*sqrt(K*T)/4)/al**3
        assert 0<self.pi<F(1,2) and self.tr<K/4 and 0<self.J<self.V
        self.planes=[]
        for i in range(115):
            t=F(11,10)**i/5000
            z=3*self.D2+t*self.H
            self.planes.append((up(z/(3+t)),up(3*z/(d*(2+t))),
                                up(3*z/(self.n2*(1+t))),up(z/(self.n3*t))))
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
    assert forms((0,2,2))==(14,12*R+2*T)
    assert forms((2,2,2))==(12,12*R)
    trial=Three()
    assert trial.w>=F(44034549,P)
    assert trial.prove(F('.571'),F('.0005'))
