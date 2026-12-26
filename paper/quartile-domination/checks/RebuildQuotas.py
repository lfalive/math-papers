"""Integer-only recreation of the one-root prices and kernels."""
from math import comb
from functools import cache
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Do not run with -O")

HERE = Path(__file__).resolve().parent.parent / "lean"
S = 10**10
M = 6322573143
CASES = (
    (108,2,1,32,28,30,7,8),
    (101,2,0,30,27,29,19,21),
    (102,2,0,30,27,29,19,21),
    (103,2,2,32,27,29,19,21),
    (147,3,1,45,41,43,49,51),
)

def coefficients():
    src = HERE / "Profile389.lean"
    text = src.read_text(encoding="utf-8-sig")
    cells = re.findall(r"def B[01] \(k : ℕ\) := digit 11 (\d+)",text)
    assert len(cells)==2
    return [[int(c)//(10**(11*k))%10**11 for k in range(24)] for c in cells]

B = coefficients()

@cache
def ways(n,i,d,u,b):
    return [(k,comb(d,k)*comb(n-i-d,u-b-k))
            for k in range(max(0,u-b-(n-i-d)), min(d,u-b)+1)]

def plan(n,x,y,u):
    m = comb(3,y)*comb(n-4,u)
    rows = {}
    for d in range(n):
        for i in range(2):
            for h in range(4):
                if i+h <= min(d,3) and d-i-h+1-i <= n-4:
                    rows[d,i,h] = sum(
                        a*c*B[b][min(23,i*x+j+k)]
                        for b in range(2)
                        for j,a in ways(3,i,h,y,b*i)
                        for k,c in ways(n-4,1-i,d-i-h,u,b*(1-i)))
    return m,(x+y+u)*M+B[x][y],rows


def scheme(n,m,a,goal,y,u,w,v):
    m0,c0,r0 = plan(n,0,2,y)
    m1,c1,r1 = plan(n,1,0,u)
    assert r0.keys()==r1.keys()
    den = (w+v)*m0*m1
    rates = [0]*n
    for (d,i,h),left in r0.items():
        rhs = w*m1*left + v*m0*r1[d,i,h]
        rates[d] = max(rates[d], (rhs+den-1)//den)
    seats = sorted((r for d,r in enumerate(rates) if d>=3 for _ in range(m-(d==3))), reverse=True)
    t = seats[n-1-a]
    low = max(0,max(rates[:3])-t)
    price = [max(0,r-t) if d>=3 else 0 for d,r in enumerate(rates)]
    assert all(0 <= r < 10**11 for r in price)
    total = (w*c0+v*c1)+(w+v)*((n-1)*t+a*low+m*sum(price)-price[3])
    assert total < (w+v)*S*goal
    print(n, len(r0), total, (w+v)*S, total/((w+v)*S))
    return t,low,sum(r*10**(11*d) for d,r in enumerate(price))


def generate(params):
    n = params[0]
    t,low,data = scheme(*params)
    head = f"""import QuotaCost389

/-! Exact row checks at order {n}. Reproduced by RebuildQuotas.py. -/
namespace WoW389.Quotas
open Pri.Arith

set_option maxRecDepth 6000
set_option maxHeartbeats 100000000

def test{n} : Scheme :=
  ⟨{','.join(map(str,params))},{t},{low},
   {data}⟩

theorem money{n} : test{n}.affordable := by decide +kernel
"""
    stages=[]
    for j in range(0,n,24):
        name = f"check{n}_{j}"
        head += f"theorem {name} : test{n}.covers {j} {min(n-j,24)} := by decide +kernel\n"
        stages.append(name)
    expr = stages[0]
    for term in stages[1:]:
        expr = f"(test{n}.covers_append {expr}\n    {term})"
    return head+f"""
theorem all{n} : test{n}.covers 0 test{n}.n :=
  {expr}

#print axioms money{n}
#print axioms all{n}
end WoW389.Quotas
"""


def main():
    for params in CASES:
        name = f"Rows{params[0]}_389.lean"
        text = generate(params)
        assert (HERE/name).read_text(encoding="utf-8-sig") == text
    print("All row charges verified.")


if __name__=="__main__":
    main()
