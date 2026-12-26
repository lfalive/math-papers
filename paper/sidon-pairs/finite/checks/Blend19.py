"""Inequalities for red rows with nonuniform input moments. See Parity19.md."""
from fractions import Fraction as F
from Pad19 import piG,clip,sqrt,step,P,m,K,T,D,E,R
def blend(q0,q1,x):return F(q0)+(F(q1)-F(q0))*x
def cbrtfrac(t):
    a,b=0,5000
    assert b**3>=t
    while b-a>1:
        h=(a+b)//2
        if h**3>=t:b=h
        else:a=h
    return b
def gbar(d):return min(F('44.151'),F('32.5')+F(45,max(d,1)))
def ratio(p2,d2):
 # integer upper bound on (d2^2 * p2)^(1/6)
 return sqrt(F(cbrtfrac(p2*d2*d2)))
def cross3(d,k=K,q=R,p=F('69.12')):
 t=d*(d-1)//2
 if t==0:return F(2000)
 a=F(d//2+d-1,3*t)
 c=cbrtfrac((k*gbar(d-1))**2*p)
 star=k*q/4+F(3,4)*c+a*k*T/8-q*q
 return star
def cross4(d,k=K,a=K,ev=E,d2=F('127.04'),p=F('69.12')):
 # k is the incoming point mass, a the old maximum
 t=min(F(1),F(3,max(d-2,1)))
 # Allow all 30 off-diagonal terms, even when a shift is repeated.
 return ((6+2*t)*k*ev+30*gbar(d-2)*T)/144+3*ratio(p,d2)*sqrt(a*T)/4

def mix(d,l,limit,preferred):
    assert 1<=d<l<=17 and limit>=1
    old=min(F(1),limit/d)
    new=min(F(1),limit/(d+1)) if preferred else F(1)
    al=F(m-2*(l-1),m);M=al*m
    # Bundle expressions with a coefficient on the incoming score.
    old2=min(old,(limit-new)/d)
    assert old2>=0
    E=blend('7.58','9.401',(3*old2+new)/4 if d>=3 else (3*old+new)/4)
    R=blend('14.39','15.33',(2*old2+new)/3 if d>=2 else (2*old+new)/3)
    D2=blend(85,'127.04',(2*old2+new)/3 if d>=2 else (2*old+new)/3)
    hp=blend(50,'69.12',old)
    J=6*cbrtfrac((K*blend(50,'69.12',(old2+new)/2)/16)**2)
    H=(2*K*E+7*F('44.151')*T)/36+3*sqrt(D2*K*T)/4
    U=(6*K*R+10*cbrtfrac((K*F('44.151'))**2*hp))/16-R**2
    U=min(U,cross3(d,K,R,blend(50,'69.12',old)))
    H=min(H,cross4(d,K,K,E,blend(85,'127.04',old),blend(50,'69.12',new)))
    assert K>8*R/al**2
    uu=U/al**4
    data=(1,int(M),E/al**4,sqrt(D2)/al**3,K/al,R/al**3,F('.0284')/al,
       (clip(l-1)+clip(l))/(2*al),H/al**5,J/al**5)
    z=sqrt((piG(d)+(1-piG(d))/d)*((l-1)*F('.485')+clip(l-1)))+F('.485')/2
    return data,z/al,uu

def bounds(l=17,limit=F(7),verbose=False):
    # ratios[d-1]/ratios[d] controls any deletion. The absolute bound
    # only uses the cheapest incoming score in the relevant set.
    limit=F(limit)
    ratios=[F(1),F(P-1,P)]
    w=ratios[-1]
    for d in range(1,l):
        def cost(preferred):
            data,z,U=mix(d,l,limit,preferred)
            seq=[x*w/ratios[-1] for x in ratios]
            assert seq[-1]==w
            return step(seq,d,3000,data,z,U)[0]
        cheap=cost(True)
        full=cost(False) if d+1<l or l<17 else None
        if verbose:print(d+1,int(w*P),cheap,full,flush=True)
        assert cheap<P
        w=F(w*(P-cheap)//1,P)
        assert w>0
        if full is not None:
            assert full<P
            ratios.append(ratios[-1]*(1-F(full,P)))
    return w,ratios[-2]/ratios[-1] if len(ratios)==l+1 else None

def two_blue():
    # After 17 red rows, each of two blue rows must avoid the old
    # 34*33 differences and doubles of the other blue target.
    M=m-34*33-2
    x=F('.055')
    assert (34*33*D/10**6)**2 <= x**3
    assert 4*(F(34,M)+x*F(m,M)**2)+F(45,M)<1

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    two_blue()
    w,_=bounds(verbose=True)
    assert w>=F(106155,P)
    print('PASS',int(w*P))
