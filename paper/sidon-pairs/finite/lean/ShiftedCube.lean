import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Finset
open scoped Classical

/- The real-space bound used after Fourier expansion in RowChecks/ShiftFour19.md.
   This file does not assume Fourier inversion or certify the external row scans. -/
set_option maxHeartbeats 1800000
namespace SidonLists.Shifted

noncomputable section

variable {A : Type*} [AddCommGroup A] [Fintype A]

def off (f : A → ℝ) (x : A) : ℝ := if x = 0 then 0 else f x

structure Row (f : A → ℝ) (K G D E : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  atZero : f 0 ≤ K
  away : ∀ x, x ≠ 0 → f x ≤ G
  allCube : ∑ x, (f x)^3 ≤ D
  offCube : ∑ x, (off f x)^3 ≤ E

def moment (f g h : A → ℝ) (u : A) := ∑ x, f x * g x * h (x+u)

lemma three_mul {x y z : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z) :
    3 * (x*y*z) ≤ x^3 + y^3 + z^3 := by
  have e : 0 ≤ (x+y+z) * ((x-y)^2+(y-z)^2+(z-x)^2) := by positivity
  linarith only [e]

lemma right_sum (u : A) (p : A → ℝ) : ∑ x, p (x+u) = ∑ x, p x :=
  Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)

lemma plain {f g h : A → ℝ} {D : ℝ}
    (a : ∀ x, 0 ≤ f x) (b : ∀ x, 0 ≤ g x) (c : ∀ x, 0 ≤ h x)
    (p : ∑ x, (f x)^3 ≤ D) (q : ∑ x, (g x)^3 ≤ D)
    (r : ∑ x, (h x)^3 ≤ D) (u : A) :
    moment f g h u ≤ D := by
  have e : ∑ x, 3 * (f x*g x*h (x+u)) ≤
      ∑ x, ((f x)^3 + (g x)^3 + (h (x+u))^3) :=
    sum_le_sum fun x _ => three_mul (a x) (b x) (c (x+u))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib,
      right_sum u (fun x => (h x)^3)] at e
  unfold moment
  linarith only [p,q,r,e]

omit [Fintype A] in
lemma off_nonneg {f : A → ℝ} (a : ∀ x, 0 ≤ f x) (x : A) : 0 ≤ off f x := by
  unfold off
  split
  · exact le_rfl
  · exact a x

variable {f g h : A → ℝ} {K G D E : ℝ}

lemma nonzero_shift (a : Row f K G D E) (b : Row g K G D E) (c : Row h K G D E)
    {u : A} (hu : u ≠ 0) :
    moment f g h u ≤ E + K^2*G + G^2*K := by
  have z := plain (off_nonneg a.nonneg) (off_nonneg b.nonneg) (off_nonneg c.nonneg)
    a.offCube b.offCube c.offCube u
  have hK : 0 ≤ K := le_trans (a.nonneg 0) a.atZero
  have hG : 0 ≤ G := le_trans (a.nonneg u) (a.away u hu)
  have point (x : A) : f x*g x*h (x+u) ≤
      off f x*off g x*off h (x+u) + (if x=0 then K^2*G else 0)
      + (if x+u=0 then G^2*K else 0) := by
    by_cases e : x = 0
    · subst x
      simp only [off, ite_true, zero_add, hu, ite_false, zero_mul, add_zero, pow_two]
      exact mul_le_mul (mul_le_mul a.atZero b.atZero (b.nonneg 0) hK)
        (c.away u hu) (c.nonneg u) (by positivity)
    by_cases t : x+u = 0
    · simp only [t, off, e, ite_false, ite_true, mul_zero, zero_add, pow_two]
      exact mul_le_mul (mul_le_mul (a.away x e) (b.away x e) (b.nonneg x) hG)
        c.atZero (c.nonneg 0) (by positivity)
    simp [off,e,t]
  have z' := sum_le_sum (s := (univ : Finset A)) (fun x _ => point x)
  rw [sum_add_distrib, sum_add_distrib, right_sum u (fun v => if v=0 then G^2*K else 0)] at z'
  simp only [sum_ite_eq', mem_univ, ite_true] at z'
  exact z'.trans (add_le_add_left (add_le_add_left z _) _)

theorem average_bound {ι : Type*} (s : Finset ι) (δ : ι → A)
    (a : Row f K G D E) (b : Row g K G D E) (c : Row h K G D E)
    (B : ℝ) (hB : E + K^2*G + G^2*K ≤ B) (hD : B ≤ D)
    (n : ℕ) (hn : (s.filter (fun i => δ i = 0)).card ≤ n) :
    ∑ i ∈ s, moment f g h (δ i) ≤ (s.card : ℝ)*B + (n : ℝ)*(D-B) := by
  have p (i : ι) : moment f g h (δ i) ≤
      B + (if δ i = 0 then D-B else 0) := by
    split
    · simpa using plain a.nonneg b.nonneg c.nonneg a.allCube b.allCube c.allCube (δ i)
    · simpa using (nonzero_shift a b c (by assumption : δ i ≠ 0)).trans hB
  have z := sum_le_sum (s := s) (fun i _ => p i)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at z
  exact z.trans (by gcongr)

-- Each input is a difference distribution scaled by one million.
theorem upper19 {ι : Type*} (s : Finset ι) (δ : ι → A)
    (a : Row f 474 89 601000000 512000000)
    (b : Row g 474 89 601000000 512000000)
    (c : Row h 474 89 601000000 512000000)
    (hs : s.card = 36) (hz : (s.filter (fun i => δ i = 0)).card ≤ 8) :
    ∑ i ∈ s, moment f g h (δ i) ≤ 36 * 551000000 := by
  have z := average_bound s δ a b c 536000000 (by norm_num) (by norm_num) 8 hz
  rw [hs] at z
  exact z.trans (by norm_num)

/-- The six translations for a fixed partition of four different targets.
    The arguments are the even targets divided by two. -/
def six (a b c d : ℤ) : Fin 6 → ℤ :=
  ![0, a+b-c-d, a-c, a-d, b-c, b-d]

def exceptions (i j : Fin 6) : Finset (Fin 6 × Fin 6) :=
  (univ : Finset (Fin 6)).diag ∪ {(i,j), (j,i)}

theorem six_count (a b c d : ℤ)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (univ.filter (fun p : Fin 6 × Fin 6 => six a b c d p.1 = six a b c d p.2)).card ≤ 8 := by
  by_cases h₁ : a+b = c+d
  · refine le_trans (card_le_card (t := exceptions 0 1) ?_) (by decide)
    rintro ⟨i,j⟩ w
    have h := (mem_filter.mp w).2
    fin_cases i <;> fin_cases j <;> simp [six,exceptions] at h ⊢ <;> omega
  by_cases h₂ : a-c = b-d
  · refine le_trans (card_le_card (t := exceptions 2 5) ?_) (by decide)
    rintro ⟨i,j⟩ w
    have h := (mem_filter.mp w).2
    fin_cases i <;> fin_cases j <;> simp [six,exceptions] at h ⊢ <;> omega
  refine le_trans (card_le_card (t := exceptions 3 4) ?_) (by decide)
  rintro ⟨i,j⟩ w
  have h := (mem_filter.mp w).2
  fin_cases i <;> fin_cases j <;> simp [six,exceptions] at h ⊢ <;> omega

theorem partition19 (a b c d : ℤ)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (δ : Fin 6 × Fin 6 → A)
    (faithful : ∀ i j, δ (i,j) = 0 → six a b c d i = six a b c d j)
    (r : Row f 474 89 601000000 512000000)
    (s : Row g 474 89 601000000 512000000)
    (t : Row h 474 89 601000000 512000000) :
    ∑ i, moment f g h (δ i) ≤ 36 * 551000000 := by
  apply upper19 univ δ r s t (by decide)
  apply le_trans (card_le_card ?_) (six_count a b c d ab ac ad bc bd cd)
  rintro ⟨i,j⟩ w
  exact mem_filter.mpr ⟨mem_univ _, faithful i j (mem_filter.mp w).2⟩

def shifts19 (a b c d : ℤ) (p : Fin 6 × Fin 6) : ZMod 1048576 :=
  ((six a b c d p.1 - six a b c d p.2 : ℤ) : ZMod 1048576)

/-- On the upper half of the band there is no extra zero shift modulo 2^20. -/
lemma no_alias19 (a b c d : ℤ)
    (ha : 393216 ≤ a ∧ a < 524288) (hb : 393216 ≤ b ∧ b < 524288)
    (hc : 393216 ≤ c ∧ c < 524288) (hd : 393216 ≤ d ∧ d < 524288)
    (i j : Fin 6) (hzero : shifts19 a b c d (i,j) = 0) :
    six a b c d i = six a b c d j := by
  have bound (k : Fin 6) : -262144 < six a b c d k ∧ six a b c d k < 262144 := by
    fin_cases k <;> simp [six] <;> omega
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (six a b c d i - six a b c d j) 1048576).mp hzero)
  have hi := bound i
  have hj := bound j
  omega

theorem cyclic19 {u v w : ZMod 1048576 → ℝ}
    (a b c d : ℤ)
    (ha : 393216 ≤ a ∧ a < 524288) (hb : 393216 ≤ b ∧ b < 524288)
    (hc : 393216 ≤ c ∧ c < 524288) (hd : 393216 ≤ d ∧ d < 524288)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (r : Row u 474 89 601000000 512000000)
    (s : Row v 474 89 601000000 512000000)
    (t : Row w 474 89 601000000 512000000) :
    ∑ i, moment u v w (shifts19 a b c d i) ≤ 36 * 551000000 :=
  partition19 a b c d ab ac ad bc bd cd _ (no_alias19 a b c d ha hb hc hd) r s t

end
end SidonLists.Shifted
#print axioms SidonLists.Shifted.average_bound
#print axioms SidonLists.Shifted.upper19
#print axioms SidonLists.Shifted.six_count
#print axioms SidonLists.Shifted.partition19
#print axioms SidonLists.Shifted.cyclic19
