import Mathlib

/-! A cubic moment bound for restricted convolutions. No primality,
normalisation or independence assumption is used in the inequalities. -/

noncomputable section
open Finset
namespace PrimePairSieve.Sparse.Packing.CubeLoss

variable {ι : Type*} (s : Finset ι)

/-- An entirely polynomial dual test for the positive part of a cube.
The input can have either sign. -/
lemma support {x h c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) :
    3*c^2*h*x - c^3*(h+h^2) ≤ (max x 0)^3 := by
  let u := Real.sqrt h
  have hu : u^2 = h := Real.sq_sqrt hh
  have hp : 0 ≤ u := Real.sqrt_nonneg _
  have h₁ := mul_nonneg (sq_nonneg (max x 0 - c*u))
    (show 0 ≤ max x 0 + 2*c*u by positivity)
  have h₂ := mul_nonneg (show 0 ≤ c^3*u^2 by positivity) (sq_nonneg (u-1))
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left x (0:ℝ))
    (show 0 ≤ 3*c^2*h by positivity)
  rw [← hu] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

/-- A nonnegative kernel B with known mass under a window h has to
pay some of its total cubic moment outside every small submeasure Z. -/
theorem loss (B Z h : ι → ℝ) {c v u p : ℝ} (hc : 0 ≤ c)
    (hh : ∀ i ∈ s, 0 ≤ h i) (hl : ∀ i ∈ s, h i ≤ 1)
    (hz : ∀ i ∈ s, 0 ≤ Z i)
    (hw : v ≤ ∑ i ∈ s, h i*B i) (hs : ∑ i ∈ s, Z i ≤ u)
    (hp : ∑ i ∈ s, (h i+(h i)^2) ≤ p) :
    3*c^2*(v-u)-c^3*p ≤ ∑ i ∈ s, (max (B i-Z i) 0)^3 := by
  have h₁ : v-u ≤ ∑ i ∈ s, h i*(B i-Z i) := by
    simp only [mul_sub, sum_sub_distrib]
    exact sub_le_sub hw ((sum_le_sum (fun i hi =>
      mul_le_of_le_one_left (hz i hi) (hl i hi))).trans hs)
  have h₂ := sum_le_sum (s := s) (fun i hi =>
    support (x := B i-Z i) (hh i hi) hc)
  simp only [mul_assoc, sum_sub_distrib, ← mul_sum] at h₂
  calc
    _ ≤ 3*c^2*(∑ i ∈ s, h i*(B i-Z i)) - c^3*(∑ i ∈ s, (h i+(h i)^2)) :=
      sub_le_sub (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left hp (by positivity))
    _ ≤ _ := by simpa only [mul_assoc] using h₂

/-- An unnormalised second moment provides the required window mass. -/
theorem window (B d : ι → ℝ) {v m t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ i ∈ s, 0 ≤ B i)
    (hm : m ≤ ∑ i ∈ s, B i) (hv : ∑ i ∈ s, (d i)^2*B i ≤ v) :
    m-t*v ≤ ∑ i ∈ s, max (1-t*(d i)^2) 0 * B i := by
  refine le_trans (sub_le_sub hm (mul_le_mul_of_nonneg_left hv ht)) ?_
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  calc
    _ = (1-t*(d i)^2)*B i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hb i hi)

lemma remainder {b z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) :
    3*b^2*z + 2*(max (b-z) 0)^3 ≤ 2*b^3+z^3 := by
  rcases le_total b z with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sq_nonneg (b-z)) (show 0 ≤ 2*b+z by positivity)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_nonneg hz (sq_nonneg (b-z))]

/-- The loss from a single submeasure, used on affine slices. -/
theorem restrict_cube (V Z : ι → ℝ) {D g : ℝ}
    (hz : ∀ i ∈ s, 0 ≤ Z i) (hv : ∀ i ∈ s, Z i ≤ V i)
    (hd : ∑ i ∈ s, (V i)^3 ≤ D) (hg : g ≤ ∑ i ∈ s, (max (V i-Z i) 0)^3) :
    ∑ i ∈ s, (Z i)^3 ≤ D-g := by
  have a : ∑ i ∈ s, ((Z i)^3 + (max (V i-Z i) 0)^3) ≤ ∑ i ∈ s, (V i)^3 := by
    apply sum_le_sum
    intro i hi
    rw [max_eq_left (sub_nonneg.mpr (hv i hi))]
    linarith only [mul_nonneg (mul_nonneg (hz i hi) ((hz i hi).trans (hv i hi)))
      (sub_nonneg.mpr (hv i hi))]
  rw [sum_add_distrib] at a
  linarith only [a,hd,hg]

/-- Two losses at once. Z models the joint kernel divided by the peak
of the common coordinate. It need not be bounded by B. -/
theorem cross (B V Z : ι → ℝ) {u d e a b : ℝ}
    (hb : ∀ i ∈ s, 0 ≤ B i) (hz : ∀ i ∈ s, 0 ≤ Z i)
    (hv : ∀ i ∈ s, Z i ≤ V i) (hs : ∑ i ∈ s, Z i ≤ u)
    (hd : ∑ i ∈ s, (B i)^3 ≤ d) (he : ∑ i ∈ s, (V i)^3 ≤ e)
    (ha : a ≤ ∑ i ∈ s, (max (B i-Z i) 0)^3)
    (hg : b ≤ ∑ i ∈ s, (max (V i-Z i) 0)^3) :
    3*(∑ i ∈ s, B i*Z i)^2 ≤ u*(2*(d-a)+(e-b)) := by
  have h₁ := restrict_cube s V Z hz hv he hg
  have h₂ := sum_le_sum (s := s) (fun i hi => remainder (hb i hi) (hz i hi))
  simp only [mul_assoc, sum_add_distrib, ← mul_sum] at h₂
  have h₃ : 3*(∑ i ∈ s, (B i)^2*Z i) ≤ 2*(d-a)+(e-b) := by
    linarith only [h₁,h₂,hd,ha]
  have pos (i : ι) (hi : i ∈ s) := mul_nonneg (sq_nonneg (B i)) (hz i hi)
  have h₄ := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => B i*Z i) hz pos (fun i _ => le_of_eq (by ring))
  calc
    _ ≤ 3*((∑ i ∈ s, Z i)*(∑ i ∈ s, (B i)^2*Z i)) := by gcongr
    _ = (∑ i ∈ s, Z i)*(3*(∑ i ∈ s, (B i)^2*Z i)) := by ring
    _ ≤ _ := mul_le_mul hs h₃ (mul_nonneg (by norm_num) (sum_nonneg pos))
      ((sum_nonneg hz).trans hs)

#print axioms loss
#print axioms window
#print axioms restrict_cube
#print axioms cross
end PrimePairSieve.Sparse.Packing.CubeLoss
