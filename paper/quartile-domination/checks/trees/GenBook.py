"""Generate the finite maximum-degree-two recurrence certificates."""
from functools import cache
from pathlib import Path
from math import comb
from itertools import product
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use without -O")

HERE=Path(__file__).resolve().parent

S=10**10
P=10**6
R=277729
Q=54000
L=10**15
Z=10**19
DEN=R*P
NUM=[R*R,Q*R,Q*Q]
PEN=[0]*5+[6100,2000]+[0]*5

B=[
[10000000000,10000000000,5046420550,2623170330,1039256306,483183568,243383260,127446036,69032690,39318104,22630464,13308341,8039317,4885361,3031726,1911575,1225264,793413,522075,347557,233596,158798,109275,75739],
[3677426857,3677426857,1748780220,790158557,384655911,195803693,104880284,58528454,33122401,19355726,11539127,6930711,4281756,2665713,1704045,1093842,716561,472810,317152,214286,144986,99816,69724,48565]]

def goal(d,j):
    def bn(a,n,k):
        return comb(n,k)*a**k*(P-a)**(n-k)
    u=sum(B[0][k]*bn(R,d,k) for k in range(d+1))
    v=sum((B[0][k+t]-B[1][k+t])*bn(R,d-j,k)*bn(Q,j,t)
          for t in range(j+1) for k in range(d-j+1))
    return (u*P-v*R)*L//(S*P**(d+1))

def fd(a,k):
    return sum((B[0][i] if a==0 else B[1][i]-B[0][i])*(-1)**(k-i)*comb(k,i)
               for i in range(k+1))

def digit(c,i):
    return c//16**i%16

def first(c):
    return next(i for i in range(6) if digit(c,i))

records={}

@cache
def solve(a,n,c):
    if c==0:
        z=Z+fd(a,n)*L//S
    else:
        y=first(c)
        b=[1,0,0,2,1,0][y]
        u=c-16**y
        choices=[]
        if y<2:
            for t in range(3):
                if digit(u,t):
                    base=u-16**t
                    choices.append((base+16**[4,5,1][t],base+16**[3,4,0][t]))
        elif y==2:
            if digit(c,2)>=3:
                base=c-3*16**2
                choices.append((base+2*16,base+2))
        else:
            choices.append((u,u))
        z=1
        for x,y in choices:
            z=max(z,solve(a,n,x)+(NUM[b]*(solve(a,n+1,y)-Z)+DEN-1)//DEN)
    assert z>0
    records[a,n,c]=z
    return z

def start():
    count=0
    for d in range(5,12):
        for n in range(d+1):
            for m in range(d+1-n):
                q=d-n-m
                if n%2 or n+2*m==0: continue
                e=n//2+m
                for x,y in product(range(3), repeat=2):
                    j=x+y
                    if x>n or y>q or j>2 or j==0 and d<7: continue
                    c0=n*16+m*16**2+q*16**5
                    c1=x+(n-x)*16+m*16**2+y*16**4+(q-y)*16**5
                    u=solve(0,0,c0)
                    v=solve(1,0,c1)
                    assert P*(u-Z)+R*(v-Z)<=goal(d,j)*P+PEN[d]*e*L,(d,n,m,x,y)
                    count+=1
    print("start",count,"states",len(records))

def word(a,n,c):
    return (16*a+n)*16**6+c

def tree(keys):
    if not keys: return ".nil"
    k=len(keys)//2
    a,n,c=keys[k]
    return f"(.node {a} {n} {c} {records[a,n,c]}\n {tree(keys[:k])} {tree(keys[k+1:])})"

def render():
    start()
    keys=sorted(records,key=lambda e:word(*e))
    blocks=[]
    def draw(keys):
        if len(keys)<=80:
            idx=len(blocks)
            blocks.append(f"def b{idx} : Book := {tree(keys)}\n")
            return f"b{idx}"
        k=len(keys)//2
        a,n,c=keys[k]
        return f"(.node {a} {n} {c} {records[a,n,c]} {draw(keys[:k])} {draw(keys[k+1:])})"
    root=draw(keys)
    out="""import DP389

/-! Integer certificates for the recurrence. -/
namespace WoW389.Lottery.DP
set_option maxRecDepth 4000
set_option maxHeartbeats 50000000

"""
    out+='\n'.join(blocks)
    out+=f"\ndef book : Book := {root}\n"
    out+="""
def tariff := lookup book

theorem certification : certify tariff book = true := by decide +kernel

theorem accepted : valid tariff := check_found certification

#print axioms accepted
end WoW389.Lottery.DP
"""
    (HERE/"Book389.lean").write_text(out,encoding="utf8")

if __name__=="__main__":
    render()
