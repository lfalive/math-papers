"""Regenerate compressed arithmetic data for the tree schedules. Python 3.11+."""
from pathlib import Path
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from functools import cache
import sys
if not __debug__:
    raise RuntimeError("Do not use -O")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(10000)

S, U, T = 10**10, 10**14, 10**18
R = U * 2**60
I, D = 3677426857, 1368993693
HERE=Path(__file__).resolve().parent
W = [tuple(map(int, row.split())) for row in (HERE/"Weights16.txt").read_text(encoding="ascii").splitlines()]
assert len(W)==159 and all(S>a>=b>=c>=0 for a,b,c in W)

def packed(data, k):
    assert all(0 <= x < 10**k for x in data)
    return sum(x*10**(k*j) for j,x in enumerate(data))

def sq(a):
    for _ in range(60):
        a = a*a//R
    return a

def logval(n,d,up):
    assert n>=d>0
    if n==d:
        return 0
    with localcontext() as ctx:
        ctx.prec=52
        w = (Decimal(n)/d).ln()*U
        z = int(w.to_integral_value(rounding=ROUND_CEILING if up else ROUND_FLOOR))
    if up:
        while R*n>sq(R+z)*d:
            z += 1
    else:
        while R*d>sq(R-z)*n:
            z -= 1
    return z

def wage(h):
    data = [logval((h+1)*S*(j+1)**(h*(j+1)),row[h-1]*160**h*j**(h*j),False)
            if row[h-1] else 0 for j,row in enumerate(W)]
    bound = sum(x[h-1]*(U+z-h*U) for x,z in zip(W,data))//(160*U)
    assert bound>=I-(h-1)*D
    return packed(data,16)

HEADER = """open Finset
namespace WoW389.Pri.Arith
noncomputable section
"""
FOOTER = """end
end WoW389.Pri.Arith
"""

def weights():
    src = "import Wage389\n\n/-! Three packed columns of weights, and lower logarithmic certificates. -/\n"+HEADER
    for h in (1,2,3):
        src+=f"def column{h} : ℕ := {packed([x[h-1] for x in W],10)}\n\n"
    src+="""def w (h j : ℕ) := digit 10 (if h=1 then column1 else if h=2 then column2 else column3) j
def Q (h j : ℕ) := (w h j:ℝ) / S
def I : ℝ := 3677426857 / S
def D : ℝ := 1368993693 / S
abbrev J := bill 160 T Q I D

theorem qnn (i j : ℕ) : 0 ≤ Q i j := by unfold Q; positivity

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem sorted : allBelow (fun j => decide (w 3 j ≤ w 2 j ∧ w 2 j ≤ w 1 j)) 159 = true := by
  decide +kernel

theorem decreasing (a h : ℕ) (ha : 1 ≤ a) (hah : a ≤ h) (hh : h ≤ 3)
    (j : ℕ) (hj : j < 160-1) : Q h j ≤ Q a j := by
  have hz := all_ok sorted j hj
  rw [decide_eq_true_eq] at hz
  apply div_le_div_of_nonneg_right _ Spos.le
  apply Nat.cast_le.mpr
  obtain rfl|rfl|rfl : h = 1 ∨ h = 2 ∨ h = 3 := by omega
  all_goals obtain rfl|rfl|rfl : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  all_goals omega

"""
    for h in (1,2,3):
        src+=f"""theorem wage{h} : target I D {h} ≤ base 160 Q {h} := by
  have hh : wageCheck (w {h}) {h} {wage(h)} {I-(h-1)*D} = true := by decide +kernel
  exact le_trans (by norm_num [target,I,D,S]) (wage_checked hh)

"""
    src+="""theorem guarantee : Guarantee (160*T) I D J := by
  refine guaranteed (by decide) (by decide) (by unfold D; positivity) qnn decreasing ?_
  intro h hp hc
  obtain rfl|rfl|rfl : h = 1 ∨ h = 2 ∨ h = 3 := by omega
  · exact wage1
  · exact wage2
  · exact wage3

#print axioms guarantee
"""
    (HERE/"Weights389.lean").write_text(src+FOOTER,encoding="utf8")


@cache
def rates(b,s):
    a = s+2*b
    if a==0:
        return 0,[0]*3
    n = 160**(a+2)
    data = [logval(n,n-j**a*((1+b)*160**2-b*j*j),True) for j in range(160)]
    nums = [(T+1)*sum(row[h]*(data[j]+data[j+1]) for j,row in enumerate(W)) for h in range(3)]
    return packed(data,16),nums

def pick(rows, name):
    return "".join(f"if {name}={j} then {x} else\n  " for j,x in enumerate(rows) if x) + "0"

def charges(n=24):
    src = "import Fees389\n\n/-! Exact logarithm tests and prices for residual rows with s+2(l-1)₊ ≤ 46. -/\n"+HEADER
    src+="set_option maxRecDepth 4000\nset_option maxHeartbeats 30000000\n\n"
    for h in (1,2,3):
        table = [packed([rates(b,s)[1][h-1] for s in range(47-2*b)],48) for b in range(n)]
        src+=f"def table{h} (b : ℕ) : ℕ :=\n  {pick(table,'b')}\n\n"
    src+="""def rates : Rates := fun h b s =>
  digit 48 (if h=1 then table1 b else if h=2 then table2 b else table3 b) s

"""
    for b in range(n):
        z = [rates(b,s)[0] for s in range(47-2*b)]
        src+=f"""def line{b} (s : ℕ) : ℕ :=
  {pick(z,'s')}

theorem test{b} : allBelow (fun s => checked rates {b} s (line{b} s)) {47-2*b} = true := by
  decide +kernel

"""
    if n==24:
        src+="""
theorem prices (h s l : ℕ) (hh : 1 ≤ h ∧ h ≤ 3) (hu : s+2*(l-1) ≤ 46) :
    ((S:ℝ)*M) * J h s l ≤ (price rates h s l:ℝ) := by
  let b := l-1
  have hb : b = l-1 := rfl
  have hl : b < 24 := by omega
  suffices ∃ z, checked rates (l-1) s z = true by
    obtain ⟨z,hz⟩ := this
    exact from_checked hh hz
  rw [← hb]
"""
        for b in range(24):
            src+=f"""  by_cases he : b = {b}
  · rw [he]
    exact ⟨_,all_ok test{b} s (by omega)⟩
"""
        src+="  omega\n\n#print axioms prices\n"
    (HERE/"Charges389.lean").write_text(src+FOOTER,encoding="utf8")

if __name__=="__main__":
    weights()
    charges()
