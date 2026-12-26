"""Closing the all-red 19-row case in the terminal interval. See Joint.md."""
from Pad19 import F,m,clip,sqrt,step,P
N=1<<19
C=F('2.42')
B=F('7.02')

def check():
    l=19
    d2=F(551)
    par=(1,m,F('19.71')*3/8,sqrt(d2)*3/8,F(120),F(30,4),0,
         (clip(l-1)+clip(l))/2,F(3736)*9/64,F(4089,16))
    w=[F(1)]
    for d in range(l):
        if d:
            v=step(w,d,10000,par,C,F(10524,16),ordinary_second=B)[0]
        else:v=1
        assert 0<v<P
        w.append(F(w[-1]*(P-v)//1,P))
        assert w[-1]>0
        print('all red',d+1,int(w[-1]*P),v,flush=True)
    return w[-1]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    check()
