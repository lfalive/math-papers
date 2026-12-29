import SparseCyclic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient

namespace SparseTransfer
open Finset
open scoped Classical
noncomputable section

def ramanujan (q a : ℕ) : ℝ :=
  ∑ d ∈ (q.gcd a).divisors, (d:ℝ) * (ArithmeticFunction.moebius (q/d) : ℝ)
def trunc (Q a : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (ArithmeticFunction.moebius q : ℝ) * ramanujan q a / (q.totient : ℝ)
def model (n J Q : ℕ) (t : Window n J) : ℝ :=
  if 2 ≤ t.val ∧ t.val ≤ radius n J then trunc Q t.val / Real.log t.val else 0
def margin (n : ℕ) : ℝ := (n:ℝ) / (Real.log n)^3
def predicts (n J Q j : ℕ) : ℝ := estimate (inject n J) (model n J Q) n J j
def correlationTest (n J Q : ℕ) :=
  smallError (inject n J) (model n J Q) n J (Nat.log 2 (J^2)+1) (margin n)
def lowerTest (n J Q : ℕ) :=
  3*J ≤ 4*((Icc 1 J).filter fun j =>
    Nat.sqrt n+2*margin n ≤ 2*predicts n J Q j).card
def upperTest (n J Q c : ℕ) :=
  3*J ≤ 4*((Icc 1 J).filter fun j =>
    predicts n J Q j+margin n ≤ (c:ℝ)*rep n).card

variable {n J Q c : ℕ}
lemma nonneg (hn : 1 ≤ n) : 0 ≤ margin n :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg
    (Real.log_nonneg (by exact_mod_cast hn)) _)

lemma enough (hn : 1 ≤ n) (h : correlationTest n J Q) (hl : lowerTest n J Q) :
    positive n J :=
  ⟨model n J Q,_,_,_, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le,nonneg hn,h,
    filter_subset _ _,hl,fun _ hj => (mem_filter.mp hj).2⟩

lemma upper (hn : 1 ≤ n) (h : correlationTest n J Q) (hl : upperTest n J Q c) :
    limited n J c :=
  ⟨model n J Q,_,_,_, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le,nonneg hn,h,
    filter_subset _ _,hl,fun _ hj => (mem_filter.mp hj).2⟩

#print axioms enough
#print axioms upper
end
end SparseTransfer
