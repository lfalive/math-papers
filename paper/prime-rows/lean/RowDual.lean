import RowCapture
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic

namespace PrimeRows
open Finset

/-- A lower bound from the aggregate Fourier coefficients over each denominator.
No individual equidistribution over prime residue classes is required. -/
theorem lower_block {α : Type} (a : Finset α) (ha : a.Nonempty)
    (z : α → ℂ) (M : ℝ) (hm : 0 ≤ M) (h : M ≤ 2*‖∑ i ∈ a, z i‖) :
    M^2 / a.card ≤ 4 * ∑ i ∈ a, ‖z i‖^2 := by
  have ht := le_trans h (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num))
  have hh := pow_le_pow_left₀ hm ht 2
  have hc := sq_sum_le_card_mul_sum_sq (s:=a) (f:=fun i => ‖z i‖)
  have hp : (0:ℝ) < a.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  apply (div_le_iff₀ hp).mpr
  linarith only [hh,hc]

theorem rational_lower {α ι : Type} (a : Finset ι) (f : ι → Finset α)
    (z : ι → α → ℂ) (M s H E : ℝ) (hm : 0 ≤ M)
    (hf : ∀ j ∈ a, (f j).Nonempty)
    (major : ∀ j ∈ a, M ≤ 2*‖∑ i ∈ f j, z j i‖)
    (sieve : (∑ j ∈ a, ∑ i ∈ f j, ‖z j i‖^2) ≤ s * H * E) :
    M^2 * (∑ j ∈ a, (1:ℝ) / (f j).card) ≤ 4*s*H*E := by
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ a, 4 * ∑ i ∈ f j, ‖z j i‖^2 := by
      apply sum_le_sum
      intro j hj
      rw [← mul_div_assoc,mul_one]
      exact lower_block _ (hf j hj) _ _ hm (major j hj)
    _ ≤ _ := by rw [← mul_sum];linarith

theorem small_mass {M s X d : ℝ} (hm : 0 ≤ M) (hs : s ≤ X) (hd : 1 ≤ d)
    (h : M ≤ 2*s*Real.sqrt d) : M^2 * Real.log (2*d) ≤ 6*M*d*X := by
  have he := log_sq (2*d) (by linarith)
  have hh : 0 < Real.sqrt d := Real.sqrt_pos_of_pos (by linarith)
  have hh' := Real.sq_sqrt (by linarith : 0 ≤ d)
  have hl : Real.log (2*d) ≤ 3*Real.sqrt d := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have hu : M*Real.log (2*d) ≤ 6*d*X := by
    have hj : M ≤ 2*X*Real.sqrt d :=
      h.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
    have ht := mul_le_mul hj hl (Real.log_nonneg (by linarith)) (by linarith)
    nlinarith only [ht,congrArg (fun x : ℝ => 6*X*x) hh']
  nlinarith only [mul_le_mul_of_nonneg_left hu hm]

#print axioms rational_lower
#print axioms small_mass
end PrimeRows
