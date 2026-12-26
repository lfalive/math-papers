"""Regenerate Lean data for the matching experiment, using the 160-grid of Appendix C."""
from pathlib import Path
import json
import sys
from math import comb
from functools import cache
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"trees"))
from Gen16 import logval, packed, S, U, T, pick
if not __debug__:
    raise RuntimeError("Use without -O")
C = json.loads((HERE.parent/"trees"/"Anchor4.json").read_text(encoding="ascii"))
O = C["Q"] + [[0]*4]
W = [[(sum(O[j//4][z] for j in range(i*3,i*3+3))+1)//3 for i in range(159)] for z in range(4)]
target = [1130498427, 2779046649, 2525365959, 2407563546]
M = 320*T*U
pre = """open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

"""
post = """end
end WoW389.Anchor
"""

def wage(z):
    h = 2 if z==0 else 1
    data = [logval((h+1)*S*(j+1)**(h*(j+1)),q*160**h*j**(h*j),False)
            if q else 0 for j,q in enumerate(W[z])]
    value = sum(q*(U+t-h*U) for q,t in zip(W[z],data))//(160*U)
    assert value >= target[z]
    return packed(data,16)

@cache
def rates(b,s):
    p = s+2*b
    if not p:
        return target
    n = 160**(p+2)
    d = [logval(n,n-j**p*((1+b)*160**2-b*j*j),True) for j in range(160)]
    totals = [(T+1)*sum(q*(d[j]+d[j+1]) for j,q in enumerate(col)) for col in W]
    return [(x+M-1)//M for x in totals]

def pickZ(items):
    return "".join(f"if z={j} then {x} else " for j,x in enumerate(items[:-1])) + str(items[-1])

def weights():
    src = "import Charges389\n\n/-! Four schedules for the matching bound. -/\n"+pre
    src += f"def anchor : ℕ := {target[0]}\n"
    src += f"def goal (z : ℕ) : ℕ := {pickZ(target)}\n"
    src += "def height (z : ℕ) : ℕ := if z=0 then 2 else 1\n\n"
    src += f"def weights (z j : ℕ) := digit 10 ({pickZ([packed(y,10) for y in W])}) j\n"
    src += """def dist (z _h j : ℕ) := (weights z j:ℝ)/S

set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

theorem enough {z : ℕ} (hz : z ≤ 3) :
    (goal z:ℝ)/S ≤ base 160 (dist z) (height z) := by
  suffices ∃ d, wageCheck (weights z) (height z) d (goal z) = true by
    obtain ⟨d,hd⟩ := this
    exact wage_checked hd
  interval_cases z
"""
    for z in range(4):
        src += f"  · exact ⟨{wage(z)}, by decide +kernel⟩\n"
    for z in range(4):
        table = [packed([rates(b,s)[z] for s in range(19-2*b)],10) for b in range(10)]
        src += f"\ndef col{z} (b : ℕ) : ℕ :=\n  {pick(table,'b')}\n"
    src += """
def debit (z s l : ℕ) :=
  let b := l-1
  digit 10 (if z=0 then col0 b else if z=1 then col1 b else if z=2 then col2 b else col3 b) s
def witness (b : ℕ) := """ + pick([f"line{j}" for j in range(10)],"b")[:-1]+"line0\n"
    src += """
def audit (b s : ℕ) : Bool :=
  let c := witness b s
  if s+2*b=0 then allBelow (fun z => decide (goal z ≤ debit z s (b+1))) 4
  else allBelow (fun j => test (s+2*b) b j (digit 16 c j)) 160 &&
    allBelow (fun z => decide (sumFee (weights z) c ≤ M * debit z s (b+1))) 4

"""
    for b in range(10):
        src += f"theorem ok{b} : allBelow (audit {b}) {19-2*b} = true := by decide +kernel\n"
    src += """
theorem verified {b s : ℕ} (h : s + 2*b ≤ 18) : audit b s = true := by
  have he : """+" ∨ ".join(f"b = {j}" for j in range(10))+" := by omega\n  rcases he with "+"|".join(["rfl"]*10)+"\n"
    for b in range(10):
        src += f"  · exact all_ok ok{b} s (by omega)\n"
    src += """
#print axioms enough
#print axioms verified
"""
    src = src.replace("  interval_cases z", "  obtain rfl|rfl|rfl|rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega")
    (HERE/"AnchorWeights389.lean").write_text(src+post,encoding="utf8")


def fee(z,s,l):
    return rates(max(0,l-1),s)[z]

def chi(i,k,h):
    z=min(h,4)-1
    if not i and k==1:
        return (C["tau"][z-1] if z>=1 else 0)-C["tau"][2]
    if k<2 or k>=8 or h>=4:return 0
    return C["slots"+str(i)][k-2][max(0,z)]

def slot(i,k,s,l):
    return max(fee(0,s,l), *(fee(h-1,s,l)-chi(i,k,h) for h in (2,3,4)))

def charge(i,k,B,r,a,P):
    K=k+1-i
    L=K-B-a-2*P
    g=B+r
    rebate=C["rebate"][min(4,k)-2] if r else 0
    val=rebate-B*chi(i,k,0)
    if g>=2:return val
    w=2*i+r
    s=w+3*P+2*g*L
    u=0 if g else L
    if P:val+=P*fee(0,s-3,u)
    if i:val+=fee(0 if r else min(4,k)-1,s-w,u)
    if L and u!=1:val+=L*slot(i,k,s-2*g,max(0,u-1))
    return val

def top(i,k):
    K=k+1-i
    return max(charge(i,k,B,r,a,P)
        for B in range(K+1) for r in range(i+1)
        for a in range(min(K-B,r)+1) for P in range((K-B-a)//2+1))

def write_num():
    src = "import AnchorWeights389\n\n/-! Integer prices for one seed and one row of a perfect-matching experiment. -/\n"+pre
    for arr,name in [(C["tau"],"tau"),(C["rebate"],"rebate")]:
        t=list(map(str,arr))
        src+=f"def {name} (k : ℕ) : ℕ := if k≤1 then 0 else if k=2 then {t[0]} else if k=3 then {t[1]} else {t[2]}\n"
    for i in (0,1):
        b=packed([0,0]+[top(i,k) for k in range(2,9)],10)
        print("row",i,[top(i,k) for k in range(2,9)])
        src+=f"def b{i} (k : ℕ) := digit 10 {b} (min k 8)\n"
        for h in (0,2,3):
            zs=[abs(chi(i,k,h)) for k in range(2,8)]
            src+=f"def c{i}{h} (k : ℕ) := digit 10 {packed([0,0]+zs,10)} (min k 8)\n"
            assert all(chi(i,k,h)<=0 if h==0 else chi(i,k,h)>=0 for k in range(2,8))
    src+="""
def tag (k : ℕ) := min k 4 - 1
def b (i k : ℕ) := if i=0 then b0 k else b1 k
def neg (i k : ℕ) := if i=0 then c00 k else c10 k
def inc (i k h : ℕ) :=
  if h=2 then if i=0 then c02 k else c12 k
  else if h=3 then if i=0 then c03 k else c13 k
  else 0
def chi (i k h : ℕ) : ℤ :=
  if i=0 ∧ k=1 then (tau h:ℤ)-tau 4
  else if h≤1 then -(neg i k:ℤ) else inc i k h
def discount (k r : ℕ) := if r=1 then rebate k else 0
def label (k r : ℕ) := if r=1 then 0 else tag k
def earn (k r : ℕ) := goal (tag k) - discount k r

def expense (i k : ℕ) : ℕ :=
  if k=0 then S
  else if k=1 then (if i=0 then anchor+2*tau 4 else S)
  else if i=0 then b0 k else S+b1 k-goal (tag k)

def slot (i k s l : ℕ) := max (debit 0 s l) (max (debit 1 s l - inc i k 2)
  (max (debit 2 s l - inc i k 3) (debit 3 s l)))

def witnessRow (i k B r p L : ℕ) :=
  let g := B+r
  let w := 2*i+r
  let s := w+3*p+2*g*L
  let u := if g=0 then L else 0
  discount k r+B*neg i k +
    (if 2 ≤ g then 0 else
      (if i=1 then debit (label k r) (s-w) u else 0) +
      p*debit 0 (s-3) u +
      (if u=1 then 0 else L*slot i k (s-2*g) (u-1)))

def rowTest (i k B r a p : ℕ) : Bool :=
  let K := k+1-i
  let L := K-B-a-2*p
  decide (r ≤ i → a ≤ r → B+a+2*p ≤ K → witnessRow i k B r p L ≤ b i k)

def profileTest (i k : ℕ) :=
  allBelow (fun B => allBelow (fun r => allBelow (fun a =>
     allBelow (rowTest i k B r a) 5) 2) 2) 10

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem all_rows : allBelow (fun i => allBelow (fun j => profileTest i (j+2)) 7) 2 = true :=
  by decide +kernel

theorem profile_ok {i k B r a p L : ℕ}
    (hi : i ≤ 1) (hk : 2 ≤ k ∧ k ≤ 8) (hr : r ≤ i)
    (ha : a ≤ r) (he : B+a+2*p+L = k+1-i) :
    witnessRow i k B r p L ≤ b i k := by
  have h1 := all_ok (all_ok all_rows i (by omega)) (k-2) (by omega)
  rw [Nat.sub_add_cancel hk.1,profileTest] at h1
  have h2 := all_ok (all_ok (all_ok (all_ok h1 B (by omega)) r (by omega)) a (by omega))
    p (by omega)
  unfold rowTest at h2
  have h3 := of_decide_eq_true h2 hr ha (by omega)
  rwa [show k+1-i-B-a-2*p=L by omega] at h3

#print axioms profile_ok
"""
    (HERE/"AnchorNum389.lean").write_text(src+post,encoding="utf8")


def write_edge():
    src = "import AnchorNum389\nimport BinRaw389\n\n/-! The incidence prices and integer binomial checks. -/\n"+pre
    for t in range(3):
        values=[0]*(12*6)
        for d,q,*e in C["edge"]:
            values[d*6+q]=e[t]+1000
        src+=f"def edge{t} : ℕ := {packed(values,10)}\n"
    src+="""
def allowance (d q t : ℕ) :=
  digit 10 (if t=0 then edge0 else if t=1 then edge1 else edge2) (6*d+q)
def loose (d q : ℕ) := d-1-2*q
def free (t : ℕ) := if t=1 then 1 else 0
def rem (d q t : ℕ) := loose d q - free t
def ok (d q t : ℕ) :=
  2*q ≤ d-1 ∧ t ≤ 2 ∧ (t=1 → 0 < loose d q) ∧ (t=2 → 0 < q)
instance (d q t : ℕ) : Decidable (ok d q t) := by unfold ok; infer_instance

def turn (t u a b i j : ℕ) : ℤ :=
  let k := a+free t*j
  let h := b+free u*i
  (j:ℤ)*chi i k h + (i:ℤ)*chi j h k
def both (t u a b : ℕ) : ℤ :=
  turn t u a b 0 1 + turn t u a b 1 0 +
    (if t=0 then 0 else turn t u a b 0 0 + turn t u a b 1 1)
def den (t : ℕ) := if t=0 then 2 else 4
def shift0 : ℕ := 10000000000
def cell (t u a b : ℕ) := (both t u a b + den t * (shift0:ℤ)).toNat

def toss (n : ℕ) (f : ℕ → ℕ) := acc (fun k => Lottery.choose n k * f k) (n+1)

def joint (d q t e r u x y : ℕ) :=
  let a := rem d q t - x-y
  let b := rem e r u - x-y
  toss x fun i => toss y fun j => toss a fun k => toss b fun h =>
    cell t u (q+i+j+k) (r+i+(y-j)+h)
def mass (d q t e r u x y : ℕ) :=
  2^x * 2^y * 2^(rem d q t - x-y) * 2^(rem e r u - x-y)
def pairTest (d q t e r u x y : ℕ) :=
  decide (joint d q t e r u x y ≤ mass d q t e r u x y * den t *
    (shift0 + allowance d q t + allowance e r u))
def edgeTest (d q t e r u : ℕ) :=
  let h := min (rem d q t) (rem e r u)
  if ok d q t ∧ ok e r u ∧ (t=0 ↔ u=0) then
    allBelow (fun x => allBelow (pairTest d q t e r u x) (h+1-x)) (h+1)
  else true
def testEdge (d e t : ℕ) :=
  allBelow (fun q => allBelow (fun r => allBelow (edgeTest d q t e r) 3)
    ((e+1)/2)) ((d+1)/2)

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

"""
    (HERE/"AnchorEdge389.lean").write_text(src+"#print axioms WoW389.Lottery.choose_ok\n"+post, encoding="utf8")
    for d in range(3,12):
        src = "import AnchorEdge389\n\n"+pre+"set_option maxRecDepth 5000\nset_option maxHeartbeats 200000000\n\n"
        for t in range(3):
            src+=f"theorem edge{d}_{t} : allBelow (fun j => testEdge {d} ({d}+j) {t}) {12-d} = true :=\n  by decide +kernel\n"
        src+=f"""
theorem cost{d} {{e t : ℕ}} (he : {d} ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge {d} e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
"""
        for t in range(3):
            src+=f"  · have h := all_ok edge{d}_{t} (e-{d}) (by omega)\n    rwa [Nat.add_sub_of_le he.1] at h\n"
        src+=f"\n#print axioms cost{d}\n"
        (HERE/f"AnchorEdge{d}_389.lean").write_text(src+post,encoding="utf8")

if __name__=="__main__":
    weights()
    write_num()
    write_edge()
