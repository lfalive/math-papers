"""Find residue choices. The generated Lean files verify their own coverage and fees."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path

codes = list(combinations_with_replacement(range(1,5),2))
sums = {r:sorted((p for p in codes if sum(p)%5==r),key=lambda p:p[0]==p[1])
        for r in range(5)}

@cache
def fee(U,pair,F):
    n=sum(pair)%5
    def ok(x):return x%5 in pair
    v=sum(ok(3*t) for t in F)
    v+=sum(ok(t-a) for t in F for a in U)
    v+=sum(ok(a)+ok(2*(n+a)) for a in U)
    v+=sum(ok(2*a-b)+ok(2*b-a)+ok(3*(a+b))+ok(3*(n+a-b))
           for a,b in combinations(U,2))
    v+=sum(ok(a+b-c)+ok(a+c-b)+ok(b+c-a) for a,b,c in combinations(U,3))
    return v

def find(k,n,A,B):
    @cache
    def search(U,T,free,bonus):
        if not T:return ()
        for i,t in enumerate(T):
            if i and not free:break
            if i and T[i-1]==t:continue
            F=T[:i]+T[i+1:]
            for p in sums[t]:
                cap=A if p[0]==p[1] else B
                if k==18 and p==(4,4):cap=366 if bonus and not F else 354
                if fee(U,p,F)>=cap:continue
                path=search(tuple(sorted(U+p)),F,free,bonus)
                if path is not None:return (p,)+path
        return None
    for T in combinations_with_replacement(range(5),n):
        path=search((),T,False,False)
        if path is None:path=search((),T,True,T==(3,)*9)
        if path is None:raise ArithmeticError((k,T))
        yield sum(codes.index(p)*10**i for i,p in enumerate(path))

def create(k,n,A,B):
    plans=list(find(k,n,A,B))
    print(k,n,len(plans),flush=True)
    out=Path(__file__).resolve().parent/f"Plan{k}.lean"
    text=f"""import ColourPlan

namespace FiveColours

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def witnesses{k} : List Plan :=
  (["""
    text+=',\n    '.join(','.join(map(str,plans[i:i+10])) for i in range(0,len(plans),10))
    text+=f"""] : List ℕ).map (unpack {n})

theorem cover{k} : witnesses{k}.map (fun P ↦ sorted (targets P)) =
    profiles (size {k}) 0 := by decide +kernel

theorem valid{k} : witnesses{k}.all (certificate {k}) = true := by decide +kernel

theorem complete{k} : Complete {k} :=
  from_table witnesses{k} cover{k} valid{k}

#print axioms cover{k}
#print axioms valid{k}
#print axioms complete{k}
end FiveColours
"""
    if not out.exists():
        with out.open("x",encoding="utf8",newline="\n") as f:
            f.write(text)
    elif out.read_text("utf8").strip()!=text.strip():
        raise ValueError(f"Plan{k} differs from the current search")

if __name__=='__main__':
    for band in [(16,6,105,223),(17,7,191,408),(18,9,367,756),(19,10,670,1383)]:
        create(*band)
