import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- An integer count is rounded down at the threshold, before translation.
   The score w, usually one million divided by a product of row lengths,
   does not need to have a fixed value for different pairs of rows. -/
noncomputable section

namespace PairTails

open Finset

def leak (b x : ℝ) : ℝ := max 0 (x - b)

lemma leak_nonneg (b x : ℝ) : 0 ≤ leak b x := le_max_left _ _

lemma decompose (b x : ℝ) : x ≤ b + leak b x := by
  linarith only [show x - b ≤ leak b x from le_max_right _ _]

lemma natural {w b : ℝ} {c : ℕ} (hw : 0 ≤ w) (h : w*c ≤ b) (q : ℕ) :
    leak b (w*q) ≤ w*((q-c:ℕ):ℝ) := by
  apply max_le (mul_nonneg hw (Nat.cast_nonneg _))
  rcases le_total c q with hc | hc
  · rw [Nat.cast_sub hc]
    linarith only [h]
  · rw [Nat.sub_eq_zero_of_le hc, Nat.cast_zero, mul_zero]
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hw).trans h)

variable {ι κ : Type*}

/-- All three external histogram tests with their weights. -/
theorem histogram (T : Finset ι) (q : ι → ℕ) {w b : ℝ} {c : ℕ}
    (hw : 0 ≤ w) (h : w*c ≤ b) :
    (∑ t ∈ T, leak b (w*q t)) ≤ w * ∑ t ∈ T, ((q t-c:ℕ):ℝ) ∧
    (∑ t ∈ T, (w*q t)*leak b (w*q t)) ≤
      w^2 * ∑ t ∈ T, (q t:ℝ)*((q t-c:ℕ):ℝ) ∧
    (∑ t ∈ T, leak b (w*q t)^2) ≤ w^2 * ∑ t ∈ T, ((q t-c:ℕ):ℝ)^2 := by
  simp only [mul_sum]
  refine ⟨sum_le_sum (fun i _ ↦ natural hw h (q i)), sum_le_sum ?_, sum_le_sum ?_⟩
  · intro i _
    exact (mul_le_mul_of_nonneg_left (natural hw h (q i))
      (mul_nonneg hw (Nat.cast_nonneg _))).trans_eq (by ring)
  · intro i _
    exact (pow_le_pow_left₀ (leak_nonneg _ _) (natural hw h (q i)) 2).trans_eq
      (by ring)

/-- Avoid an ambient interval assumption. Values outside T have zero cost. -/
theorem sample (S : Finset ι) (T : Finset κ) {y : ι → κ} (hy : Set.InjOn y S)
    (F : κ → ℝ) (hF : ∀ x, 0 ≤ F x) (hT : ∀ x ∉ T, F x = 0) :
    (∑ i ∈ S, F (y i)) ≤ ∑ x ∈ T, F x := by
  classical
  rw [← sum_image hy]
  calc
    _ ≤ ∑ x ∈ (S.image y ∪ T), F x :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun x _ _ ↦ hF x)
    _ = _ := (sum_subset subset_union_right (fun x _ hx ↦ hT x hx)).symm

/-- Condition a two-row convolution on any injective affine function
    of an independent endpoint. -/
theorem first (S : Finset ι) (T : Finset κ) {y : ι → κ} (hy : Set.InjOn y S)
    (B : κ → ℝ) (hT : ∀ x ∉ T, B x = 0) {b m A : ℝ}
    (hb : 0 ≤ b) (hm : m ≤ S.card) (hA : 0 ≤ A)
    (h : (∑ x ∈ T, leak b (B x)) ≤ m*A) :
    (∑ i ∈ S, B (y i)) ≤ S.card*(b+A) := by
  have hh := sample S T hy (fun x ↦ leak b (B x)) (fun _ ↦ leak_nonneg _ _)
    (fun x hx ↦ by simp [leak,hT x hx,hb])
  calc
    _ ≤ ∑ i ∈ S, (b + leak b (B (y i))) := sum_le_sum (fun i _ ↦ decompose _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [hh,h,mul_le_mul_of_nonneg_right hm hA]

/-- The weighted excess test gives a simultaneous second moment bound. -/
theorem second (S : Finset ι) (T : Finset κ) {y : ι → κ} (hy : Set.InjOn y S)
    (B : κ → ℝ) (hB : ∀ x, 0 ≤ B x) (hT : ∀ x ∉ T, B x = 0)
    {b m V R : ℝ} (hb : 0 ≤ b) (hm : m ≤ S.card) (hV : 0 ≤ V)
    (h : (∑ x ∈ T, B x*leak b (B x)) ≤ m*V)
    (hR : (∑ i ∈ S, B (y i)) ≤ S.card*R) :
    (∑ i ∈ S, B (y i)^2) ≤ S.card*(b*R+V) := by
  have hh := sample S T hy (fun x ↦ B x*leak b (B x))
    (fun x ↦ mul_nonneg (hB x) (leak_nonneg _ _))
    (fun x hx ↦ by simp [hT x hx])
  calc
    _ ≤ ∑ i ∈ S, (b*B (y i) + B (y i)*leak b (B (y i))) := by
      refine sum_le_sum fun i _ ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left (decompose b (B (y i))) (hB (y i))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      linarith only [hh,h,mul_le_mul_of_nonneg_right hm hV,mul_le_mul_of_nonneg_left hR hb]

#print axioms histogram
#print axioms sample
#print axioms first
#print axioms second
end PairTails
