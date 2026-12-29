import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace PrimeRows
open Finset Real

/-- Logarithmic concentration on arbitrary frequency sets. -/
def Control {α : Type} (s : Finset α) (f : α → ℝ) (D : ℝ) :=
  ∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, f i ≤ D * log (2 * u.card)

theorem log_sq (x : ℝ) (hx : 1 ≤ x) : log x ^ 2 ≤ 4*x := by
  have hp : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hp)
  rw [Real.log_sqrt hp.le] at h
  have he := pow_le_pow_left₀ (Real.log_nonneg hx)
    (show log x ≤ 2 * Real.sqrt x by linarith) 2
  rw [mul_pow, Real.sq_sqrt hp.le] at he
  linarith

theorem level_size {x D : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ D) (k : ℕ)
    (h : x ≤ 2^(k+1)*D*log (2*x)) :
    log (2*x) ≤ 2*log D + 2*k + 6 := by
  have hm := pow_le_pow_left₀ (by linarith : 0 ≤ x) h 2
  rw [mul_pow] at hm
  have hj := mul_le_mul_of_nonneg_left (log_sq (2*x) (by linarith)) (sq_nonneg (2^(k+1)*D))
  have hb : 2*x ≤ 16*(2^(k+1)*D)^2 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0<x)
    linarith only [hm,hj]
  have ht := Real.log_le_log (by linarith : 0<2*x) hb
  have hp : 0 < D := by linarith
  conv at ht =>
    rhs
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
        Real.log_mul (by positivity) hp.ne',Real.log_pow]
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow] at ht
  push_cast at ht
  nlinarith [show (0:ℝ) ≤ k by positivity]

theorem level_control {α : Type} (s : Finset α) (a b : α → ℝ) (C D : ℝ)
    (hc : 0 ≤ C) (hd : 1 ≤ D) (hA : Control s a C) (hB : Control s b D) (k : ℕ) :
    (∑ i ∈ s with 1 ≤ 2^(k+1)*b i, a i) ≤ C*(2*log D + 2*k + 6) := by
  let u := s.filter (fun i => 1 ≤ 2^(k+1)*b i)
  have hu : u ⊆ s := filter_subset _ _
  by_cases h : u.Nonempty
  · refine (hA u hu h).trans (mul_le_mul_of_nonneg_left (level_size ?_ hd k ?_) hc)
    · exact_mod_cast card_pos.mpr h
    have hh : ∑ _i ∈ u, (1:ℝ) ≤ ∑ i ∈ u, 2^(k+1)*b i :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hh
    rw [mul_assoc]
    exact le_trans hh (mul_le_mul_of_nonneg_left (hB _ hu h) (by positivity))
  change ∑ i ∈ u, a i ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  have := Real.log_nonneg hd
  positivity

#print axioms level_control
end PrimeRows
