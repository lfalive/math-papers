"""Integer verification of small-band packing and the two nonzero classes mod 3."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from SmallInputs import F,config,offdiag
from Progress20 import step,root,up,P
from math import comb

def sqrt(x):
    return F(root(up(x)*P),P)
def params(k,count):
    M,E,D,T,R,pi,peak=config(k)
    K=F(10**6,M)
    J,H={19:('914.3',835),18:('3554.8',3315),
         17:('14013.6',13277),16:('52807.7',50764)}[k]
    J=F(J)
    X=(offdiag(k,count)+offdiag(k,count-1))/2
    assert K>2*T and 0<pi<F(1,2)
    assert (J/6)**3>=(K*D*D/16)**2
    assert H>=(K*2*E+7*peak*T)/36+3*D*sqrt(K*T)/4
    return (count,M,E,D,K,R,pi,X,H,J)
def good(k,count):
    w=[F(1)]
    inputs=params(k,count)
    for d in range(count):
        cost,_=step(w,d,60000,inputs)
        y=w[-1]*(1-F(cost,P))
        w.append(F(y*P//1,P))
        assert w[-1]>0,(k,d)
    return w[-1]
def append_other(t,k,s,w):
    # t fixed majority rows, s out of k minority rows already present
    _,m,e,d,K,r,pi,x,h,J=params(19,k)
    _,_,_,T,_,_,peak=config(19)
    v=1/w-1
    bill=F(2*(k-1)+2*t,m)
    bill+=(8*(s*pi+sqrt(s*v*pi*(1-pi)))+4*(F(s,2)+sqrt(s*(s+v)*(x+F(1,4)))))/m
    n0=48*comb(s,2)
    n1=8*(comb(t,2)+s*t)
    n=n0+n1
    q=(n0*r+n1*T)/n
    f1=F(max(8*(t-1+s),8*t+48*(s-1) if s else 0),n)
    f2=F(48 if s>=2 else 8,n)
    V=K*q-q*q
    assert f1>=f2 and V>=J
    bill+=n*(q+sqrt(v*(f1*J+f2*(V-J))))/10**6
    if s:
        n0=48*comb(s,3)
        n1=32*s*comb(t,2)
        n=n0+n1
        h1=(3*K*e+5*peak*T)/32+3*d*sqrt(K*T)/4
        hbar=(n0*h+n1*h1)/n
        f1=F(max(48*comb(s-1,2)+32*comb(t,2),32*s*(t-1)),n)
        f2=F(max(48*(s-2),32*(t-1),32*s),n)
        f3=F(48 if s>=3 else 32,n)
        def quad(y):
            return sqrt((3*d*d+y*hbar)*(1/(3+y)+v*max(f1/(2+y),f2/(1+y),f3/y)))
        bill+=n*min(quad(F(11,10)**j/1000) for j in range(85))/10**6
    assert bill<1,(s,t,float(w),float(bill))
    return F(w*(1-bill)*P//1,P)

def last_three():
    # D is the difference set of any good 32 endpoints, with zero omitted.
    _,m,e,d,K,r,pi,x,h,J=params(19,3)
    survival=1-F(32*31+4,m)
    diff=F(32,m)+F(32*31*130+180,4000*1000)
    own=(8*pi+4*(F(1,2)+sqrt(x+F(1,4))))/m
    return 1-3*(4*diff+own)/survival**2-F(48,10**6)*r/survival**3

def split19():
    for t in range(10,16):
        k=19-t
        w=good(19,t)
        for s in range(k):
            w=append_other(t,k,s,w)
        assert w>0
        print('19 rows, groups',t,k,int(w*P))
    w=last_three()
    assert w>0
    print('16+3 conditional on the selected sublists',int(w*P))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for k,c in [(16,8),(17,10),(18,12),(19,16)]:
        print('band',k,'count',c,'lower billionths',int(good(k,c)*P))
    split19()
