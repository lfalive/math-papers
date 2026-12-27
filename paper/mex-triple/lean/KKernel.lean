import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace Kimberling

open MeasureTheory intervalIntegral
noncomputable section

def weight (z : ℂ) (t : ℝ) := Complex.exp (-z * t)

def edge (u : ℝ → ℝ) (z : ℂ) (h b : ℝ) :=
  weight z h * ∫ t in (b-h)..b, (u t : ℂ) * weight z t

def boundary (u : ℝ → ℝ) (z : ℂ) (p q b : ℝ) :=
  edge u z p b + edge u z q b

theorem weight_add (z : ℂ) (t h : ℝ) : weight z (t+h) = weight z t * weight z h := by
  simp [weight, mul_add, Complex.exp_add]

theorem weight_norm (z : ℂ) (t : ℝ) : ‖weight z t‖ = Real.exp (-z.re*t) := by
  simp [weight,Complex.norm_exp]

theorem weighted_integrable (u : ℝ → ℝ) (z : ℂ) (a b : ℝ)
    (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun t => (u t : ℂ) * weight z t) volume a b := by
  have hw : Continuous (weight z) := by unfold weight; fun_prop
  simpa only [Complex.real_smul] using hu.smul_continuousOn hw.continuousOn

theorem integral_bound (u : ℝ → ℝ) (z : ℂ) (a b L : ℝ)
    (hz : 0 < z.re) (hab : a ≤ b) (hu : ∀ t ∈ Set.Ioc a b, |u t| ≤ L) :
    z.re * ‖∫ t in a..b, (u t : ℂ) * weight z t‖ ≤
      L * (Real.exp (-z.re*a) - Real.exp (-z.re*b)) := by
  have h : ‖∫ t in a..b, (u t : ℂ) * weight z t‖ ≤
      ∫ t in a..b, L * Real.exp (-z.re*t) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · filter_upwards with t ht
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,weight_norm]
      exact mul_le_mul_of_nonneg_right (hu t ht) (Real.exp_pos _).le
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have e : -z.re * (∫ t in a..b, Real.exp (-z.re*t)) =
      Real.exp (-z.re*b) - Real.exp (-z.re*a) := by
    rw [← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left,integral_exp]
  rw [intervalIntegral.integral_const_mul] at h
  refine (mul_le_mul_of_nonneg_left h hz.le).trans_eq ?_
  linear_combination -L * e

theorem edge_bound (u : ℝ → ℝ) (z : ℂ) (h b L : ℝ)
    (hz : 0 < z.re) (hh : 0 ≤ h) (hu : ∀ t ∈ Set.Ioc (b-h) b, |u t| ≤ L) :
    z.re * ‖edge u z h b‖ ≤ L * Real.exp (-z.re*b) * (1 - ‖weight z h‖) := by
  unfold edge
  rw [norm_mul,mul_left_comm]
  have g := integral_bound u z _ _ L hz (by linarith : b-h ≤ b) hu
  refine (mul_le_mul_of_nonneg_left g (norm_nonneg (weight z h))).trans_eq ?_
  have e : ‖weight z h‖ * Real.exp (-z.re*(b-h)) = Real.exp (-z.re*b) := by
    rw [weight_norm,← Real.exp_add]
    congr 1
    ring
  linear_combination L * e

theorem boundary_bound (u : ℝ → ℝ) (z : ℂ) (p q b L : ℝ)
    (hz : 0 < z.re) (hp : 0 ≤ p) (hq : p ≤ q) (hL : 0 ≤ L)
    (hroot : weight z p + weight z q = -1)
    (hu : ∀ t ∈ Set.Ioc (b-q) b, |u t| ≤ L) :
    z.re * ‖boundary u z p q b‖ ≤ L * Real.exp (-z.re*b) := by
  have hp' := edge_bound u z p b L hz hp fun t ht => hu t ⟨by linarith [ht.1],ht.2⟩
  have hq' := edge_bound u z q b L hz (hp.trans hq) hu
  have h := norm_add_le (weight z p) (weight z q)
  rw [hroot,norm_neg,norm_one] at h
  have ht := mul_le_mul_of_nonneg_left h (mul_nonneg hL (Real.exp_pos (-z.re*b)).le)
  unfold boundary
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hz.le).trans ?_
  linarith

#print axioms Kimberling.integral_bound
#print axioms Kimberling.boundary_bound

end
end Kimberling
