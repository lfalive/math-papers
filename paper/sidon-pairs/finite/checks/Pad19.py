"""Deficits and interactions for the last mixed rows of band 19.
All residual costs are rounded upward using integers in billionths.
The hypotheses are the independent row, difference and overlap checks.
"""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from Progress20 import step, P, up, root, a_limit
from SmallInputs import config
from Palette import pair_coeff, forms
m,E,D,T,R,_,_=config(19)
K=F(10**6,m)
J=F('914.3')
def sqrt(x):
    return F(root(up(x)*P),P)
def div(x,y):
    return -(-x//y)
def clip(t):
    # Ordered support excess, see PairSupport19.py.
    return F(t*(t-1)*90,1000)+F(".0065")*(t>=2)
def piG(d):
    # Maximal average of the largest d-1 off-diagonal entries, PairGram19.py.
    if d==1:return F(1)
    return F([378,378,375,369,365,362,361,360,359,358,357,356,355,355,354,354][d-1],1000)

@lru_cache(None)
def red(l):
    M=m-2*(l-1)
    alpha=F(M,m)
    assert 1<=l<=16 and F(0)<alpha<=1
    X=(clip(l-1)+clip(l))/2
    par=(1,M,E/alpha**4,D/alpha**3,K/alpha,R/alpha**3,F('.0284')/alpha,
         X/alpha,F(835)/alpha**5,J/alpha**5)
    w=[F(1)]
    for d in range(l):
        if d:
            norm=piG(d)+(1-piG(d))/d
            z=sqrt(norm*((l-1)*F('.485')+clip(l-1)))+F('.485')/2
            cost=step(w,d,500,par,z/alpha)[0]
        else:cost=1
        w.append(F(w[-1]*(P-cost)//1,P))
        assert w[-1]>0
    return w[-1],w[-2]

class Bill:
    def __init__(self,d,c,b=0):
        assert 4<=d<=16 and 2<=c<=4 and d+c<=19 and (b==0 or (d,c,b)==(16,2,1))
        self.d,self.c,self.b=d,c,b
        self.w,self.prev=red(d)
        al=self.al=F(m-2*(d-1),m)
        self.M=m-2*(d-1)
        self.n2=comb(d,2)
        self.n3=comb(d,3)
        self.J=J/al**5
        self.D2=D**2/al**4
        self.H=F(1000)/al**3
        self.tr=(12*R+8*T)/(20*al**2)
        self.V=K*self.tr-self.tr**2
        assert 0<self.J<self.V and K>2*self.tr
        self.planes=[]
        for i in range(115):
            t=F(11,10)**i/5000
            z=3*self.D2+t*self.H
            self.planes.append((up(z/(3+t)),up(3*z/(d*(2+t))),
                                up(3*z/(self.n2*(1+t))),up(z/(self.n3*t))))
        # New C row against d A rows, retaining the targets of all later rows.
        self.pi=F('.261')/al
        assert self.pi<F(1,2)
        self.y=F(2*d)*sqrt(F(1,4)+self.off(d-1))+F(2*d)*sqrt(F(1,4)+self.off(c))
        self.s=d+b+2*d+2*d*self.pi
    def off(self,k):
        return (k-1)*(F('.137')*k+F('.131'))
    def cap(self,s):
        w=self.w*s
        return up(1/w-1),a_limit(self.d,w,self.prev/w-1)
    def budget(self,s,lim,verbose=False):
        d=self.d
        v,U=self.cap(s)
        jj,V=up(self.J),up(self.V)
        ax=up(self.s)
        yy=up(self.y)
        zz=up(4*self.d*self.pi*(1-self.pi))
        def box(a,h,u,b):
            pair=div(10**6*(ax+root(yy*(yy+div(yy*h,d*P)))+root(zz*h)),self.M)
            r=div(2*h,d)
            t=div(b,self.n2)
            sigma=(root(V*(r+t)) if r*V<=jj*(r+t) else
                   root(r*jj)+root(t*(V-jj)))
            triple=20*self.n2*(up(self.tr)+sigma)
            val=min(q*P+x*h+y*b+z*(v-a-u) for q,x,y,z in self.planes)
            quad=24*self.n3*root(val)
            return div(pair+triple+quad,10**6)
        todo=[(0,U,0,v)]
        steps=0
        while todo:
            a,h,u,b=todo.pop()
            h=min(h,v-u)
            b=min(b,v-a)
            if a>h or u>b:continue
            steps+=1
            top=box(a,h,u,b)
            if top<=lim:continue
            if box(h,h,u,u)>lim or steps>12000:return False,steps
            if (h-a)*d>=b-u and h-a>1:
                x=(h+a)//2
                todo.extend(((a,x,u,b),(x,h,u,b)))
            elif b-u>1:
                x=(b+u)//2
                todo.extend(((a,h,u,x),(a,h,x,b)))
            else:return False,steps

        return True,steps
    def pairs(self):
        v,a=self.cap(F(1))
        u=F(a,P)
        n=self.n2
        al=self.al
        q2=20*n*D/al*sqrt(1+2*u/self.d+(F(v,P)-u)/n)/10**6
        q1=14*self.d*(T/al+sqrt(u*self.J/(2*self.d)))/10**6
        x,y,z=pair_coeff((self.d,self.b,self.c),2,2)
        assert z==0
        q0=(x+y)/m
        t1=18*self.d*D/al*sqrt(1+u/self.d)/10**6
        t0=12*T/10**6
        b2=(q2+q1+q0)*comb(self.c,2)
        b3=(t1+t0)*comb(self.c,3)
        b4=18*E/10**6*comb(self.c,4)
        return (b2,b3,b4)
    def prove(self,cut,margin):
        sums=self.pairs()
        joint=sum(x/cut**(i+2) for i,x in enumerate(sums) if x)
        residual=(1-joint-margin)/self.c
        print('pre',self.d,self.b,self.c,int(self.w*P),int(self.prev*P),
              'multi',up(joint),'solo budget',up(residual),flush=True)
        assert residual>0
        # s is the proportion of the old good event where the new
        # row retains less than cut. Cover the continuous interval.
        todo=[(residual,F(1))]
        cells=steps=0
        while todo:
            left,right=todo.pop()
            cap=P*(1-cut+cut*residual/right)
            ok,t=self.budget(left,cap//1)
            steps+=t
            if ok:
                cells+=1
                continue
            if right-left<F(1,5000):
                print('STALL',float(left),float(right),float(cap/P),t,steps,cells)
                return False
            mid=(left+right)/2
            todo.extend(((left,mid),(mid,right)))
        print('PASS',cells,steps,'remaining',margin,flush=True)
        return True


def blue():
    # Add a single B row after two C rows. Normalize by its own size.
    h=F(m-30,m)
    W,_=red(16)
    slack=1122+4*(1122-960)+45
    width=4*960
    top=F(0)
    for size in range(m,slack+width+1):
        p=size*T/(10**6*h**2)
        level=F(8*(size-slack),width)
        assert 0<p<1 and level>4
        tail=sum((j-4)*comb(8,j)*p**j*(1-p)**(8-j) for j in range(5,9))
        top=max(top,tail/(level-4))
    print('matching upper (ppb)',up(top),'penalty',up(4*top/W))
    assert 4*top/W<=F('.025')

def inputs():
    assert (m,E,D,T,R)==(4222,F('9.401'),F('11.271'),F('18.20'),F('15.33'))
    assert K>2*R and (J/6)**3>=(K*D**2/16)**2
    assert F(835)>= (2*K*E+7*F('44.151')*T)/36+3*D*sqrt(K*T)/4
    assert forms((0,0,2))==(20,12*R+8*T)
    assert forms((0,2,2))[0]==14 and forms((2,2,2))[0]==12
    for j,t in enumerate((24,20,18,18),1):
        assert forms((0,)*(4-j)+(2,)*j)[0]==t

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    inputs()
    blue()
    assert Bill(16,2,1).prove(F('.500'),F('.035'))
    assert Bill(15,4).prove(F('.672'),F('.001'))
