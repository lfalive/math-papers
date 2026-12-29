import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two quadratics in s with polynomial coefficients in r.
The rank test is the explicit Sylvester determinant. -/

noncomputable section
open Polynomial

namespace SingerCarry

variable {K : Type*} [Field K]

structure Quad (K : Type*) [Field K] where
  a : K[X]
  b : K[X]
  c : K[X]

namespace Quad

def atPair (F : Quad K) (r s : K) :=
  F.a.eval r * s ^ 2 + F.b.eval r * s + F.c.eval r

def bound (F : Quad K) (n : ℕ) :=
  F.a.natDegree ≤ n ∧ F.b.natDegree ≤ n ∧ F.c.natDegree ≤ n

def elim (F Q : Quad K) :=
  (F.a * Q.c - F.c * Q.a) ^ 2 - (F.a * Q.b - F.b * Q.a) * (F.b * Q.c - F.c * Q.b)

theorem elim_root {F Q : Quad K} {r s : K}
    (hF : F.atPair r s = 0) (hQ : Q.atPair r s = 0) : (F.elim Q).eval r = 0 := by
  obtain hf := (add_eq_zero_iff_eq_neg.mp (show F.c.eval r +
    (F.a.eval r * s ^ 2 + F.b.eval r * s) = 0 by rw [add_comm]; exact hF))
  obtain hq := (add_eq_zero_iff_eq_neg.mp (show Q.c.eval r +
    (Q.a.eval r * s ^ 2 + Q.b.eval r * s) = 0 by rw [add_comm]; exact hQ))
  simp only [elim, eval_sub, eval_pow, eval_mul, hf, hq]
  ring

theorem elim_degree {F Q : Quad K} (hf : F.bound 4) (hq : Q.bound 2) :
    (F.elim Q).natDegree ≤ 12 := by
  have hpair {a b c d : K[X]} (ha : a.natDegree ≤ 4) (hb : b.natDegree ≤ 2)
      (hc : c.natDegree ≤ 4) (hd : d.natDegree ≤ 2) :
      (a * b - c * d).natDegree ≤ 6 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add ha hb))
      (natDegree_mul_le.trans (add_le_add hc hd)))
  unfold elim
  rw [sq]
  apply (natDegree_sub_le _ _).trans
  have hac := hpair hf.1 hq.2.2 hf.2.2 hq.1
  exact max_le (natDegree_mul_le.trans (add_le_add hac hac))
    (natDegree_mul_le.trans (add_le_add (hpair hf.1 hq.2.1 hf.2.1 hq.1)
      (hpair hf.2.1 hq.2.2 hf.2.2 hq.2.1)))

theorem candidates {F Q : Quad K} (hf : F.bound 4) (hq : Q.bound 2)
    (ha : F.a.eval 0 ≠ 0) (hb : F.b.eval 0 = 0) (hc : F.c.eval 0 = 0)
    (hd : Q.c.eval 0 ≠ 0) :
    ∃ S : Finset K, S.card ≤ 12 ∧ ∀ r s : K, F.atPair r s = 0 → Q.atPair r s = 0 → r ∈ S := by
  classical
  have hz : (F.elim Q).eval 0 ≠ 0 := by simp [elim, hb, hc, ha, hd]
  have hn : F.elim Q ≠ 0 := fun h => hz (by rw [h, eval_zero])
  refine ⟨(F.elim Q).roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (elim_degree hf hq)), ?_⟩
  intro r s hr hs
  exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (elim_root hr hs))

end Quad

#print axioms Quad.elim_root
#print axioms Quad.elim_degree
#print axioms Quad.candidates

end SingerCarry
