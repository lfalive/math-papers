from pathlib import Path
import json
from math import prod
here=Path(__file__).resolve().parent
base="""import Cases389

open WoW389.Pri.Arith
namespace WoW389.Probe

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000
"""
cases=[json.loads(x) for x in (here/"Profiles4.jsonl").read_text(encoding="ascii").splitlines()]
def vec(seq,k=2):
    return f"(digit {k} {sum(x*10**(k*j) for j,x in enumerate(seq))})"
def one(j,row):
    n,r,N,(plans,costs,fees,gap)=row
    a=(n-16+3)//4
    if n in [28,29,30] and not r:a=4
    b=min(a,2)
    assert sum(N)+len(r)==n-b
    q=10**23
    if len(costs)<=n+1:costs+=[q]*(n+2-len(costs))
    for d in range(len(costs)):
        if d<=1 or d>=n or (d==2 and a==b) or (d==4 and len(r)>=2):costs[d]=q
    hdr=f"def testS{j} : Shape := ⟨{n},{a},{len(r)},{vec(r)},{vec(N)}⟩\n"
    plans=",\n  ".join(f"⟨{w},{t},{vec(h)}⟩"for w,t,h in plans)
    hdr+=f"def testB{j} : Book := ⟨{vec(costs,24)},{vec(fees,24)},\n  [{plans}]⟩\n"
    hdr+=f"theorem test{j} : testS{j}.check testB{j} = true := by decide +kernel\n"
    return hdr
def cost(row):
    n,r,N,(plans,costs,fees,gap)=row
    return prod(x+1 for x in N)*sum(x>0 for x in N)*len(plans)

def twin(row):
    n,r,N,(plans,costs,fees,gap)=row
    if not r:return row
    def flip(i):return i//4*4+i%2*2+i//2%2
    def rev(xs):return [xs[flip(j)]for j in range(len(xs))]
    return [n,list(map(flip,[r[1],r[0],*r[2:]])),rev(N),[[[w,flip(t),rev(h)] for w,t,h in plans],costs,rev(fees),gap]]

def full():
    for row in cases:
        yield row
        t=twin(row)
        if t[:3]!=row[:3]:yield t

def chunk(k,ids):
    name=f"Part{k}_389"
    src=base+"".join(one(j,row)for j,row in ids)
    seq=",".join(f"testS{j}"for j,row in ids)
    src+=f"\ndef part{k} : List Shape := [{seq}]\n"
    src+=f"theorem part{k}_ok (s : Shape) (h : s ∈ part{k}) : ∃ c, s.check c = true := by\n"
    src+=f"  simp only [part{k},List.mem_cons,List.not_mem_nil,or_false] at h\n  rcases h with "+"|".join("rfl"for _ in ids)+"\n"
    for j,row in ids:src+=f"  · exact ⟨_,test{j}⟩\n"
    src+=f"\n#print axioms part{k}_ok\nend WoW389.Probe\n"
    (here/(name+".lean")).write_text(src,encoding="utf8")
    return name
def build():
    ids=[]; names=[]; total=0; count=0
    for j,row in enumerate(full()):
        total+=cost(row)
        count+=1
        ids.append((j,row))
        if total>=85000 or len(ids)>=30:
            names.append(chunk(len(names),ids))
            print(names[-1],total,len(ids))
            ids=[]
            total=0
    if ids:
        names.append(chunk(len(names),ids))
        print(names[-1],total,len(ids))
    print(count,len(names))
    src="".join(f"import {name}\n" for name in names)
    src+=base[base.index('open '):]
    src+="\ndef bank := "+" ++ (".join(f"part{k}"for k in range(len(names)))+")"*(len(names)-1)+"\n"
    src+=f"theorem bank_ok (s : Shape) (h : s ∈ bank) : ∃ c, s.check c = true := by\n"
    src+=f"  simp only [bank,List.mem_append] at h\n  rcases h with "+"|".join("h"for _ in names)+"\n"
    for k in range(len(names)):src+=f"  · exact part{k}_ok s h\n"
    src+="\n#print axioms bank_ok\nend WoW389.Probe\n"
    (here/"Bank389.lean").write_text(src,encoding="utf8")
    return names+["Bank389"]
if __name__=='__main__':
    build()
