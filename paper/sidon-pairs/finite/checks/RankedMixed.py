"""Band 19. Seven order statistics and the three shifts of a mixed row."""
from fractions import Fraction as F
from Mixed17 import Last, charge, al, bounds, TOP
from Pad19 import K, E, T, P, up, sqrt
from Blend19 import ratio

LIMIT=F(51,8)
THRESHOLDS=(11,16,21,29,42,59,81)
SCALE=256

class RankedLast(Last):
    def __init__(self,w,rev):
        super().__init__(w,rev,LIMIT)
        d=self.d
        ev,dv,off,_,_,_=bounds(LIMIT/d)
        pk=F('44.151')
        exc=(K*K*pk+K*pk**2)/10**6
        # Only take the off-zero saving on ordinary rows.
        nonzero=((TOP[1]+2*off)/3+exc)/al**4
        self.D2=(self.D2+2*nonzero)/3
        kc=F(10**6,4275)
        e=(3*ev+E)/4
        cross=F('42.296')*T
        other=ratio(TOP[3],dv)*sqrt(K*T)
        self.H=(kc*e/12+cross/6+3*other/4)/al**3
        self.planes=[]
        for i in range(115):
            t=F(11,10)**i/5000
            z=3*self.D2+t*self.H
            self.planes.append((up(z/(3+t)),up(3*z/(d*(2+t))),
                                up(3*z/(self.n2*(1+t))),up(z/(self.n3*t))))

def verify():
    rat=[F(1),F(P-1,P)]
    w=rat[-1]
    assert tuple(sorted(set(THRESHOLDS)))==THRESHOLDS
    for d in range(1,17):
        j=17-d
        y=F(THRESHOLDS[j-1],SCALE) if j<=len(THRESHOLDS) else F(1)
        a=charge(d,LIMIT,True,w,rat,2500,threshold=y)
        b=charge(d,LIMIT,False,w,rat,2500)
        assert 0<=a<=b<P
        rat.append(rat[-1]*(1-F(b,P)))
        w=F(w*(P-a)//1,P)
        assert w>0
        print(d+1,int(w*P),a,b)
    rev=rat[-2]/rat[-1]
    assert w>=F(7715223,P) and rev<F('9.831')
    z=RankedLast(w,rev)
    ok,steps=z.budget(F(1),P-500000)
    assert ok
    residual=F(1,2000)-F(1,4275)
    assert w*residual>F(2,10**6)
    print('PASS',w,rev,'rectangles',steps,'mixed margin',residual)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify()
