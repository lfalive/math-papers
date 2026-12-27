import PExclude
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PrimeLaw.Sift
open Finset

theorem eighthRoot (x : ℕ) :
    ∃ z : ℕ, z^8 ≤ x ∧ x < (z+1)^8 := by
  let z := x.sqrt.sqrt.sqrt
  refine ⟨z,?_,?_⟩
  · rw [show z^8 = ((z^2)^2)^2 by ring]
    exact Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (le_refl _)))
  · rw [show (z+1)^8 = (((z+1)^2)^2)^2 by ring]
    exact Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)))

lemma root_log {x z : ℕ} (hx : 1 < x) (hz : 64 ≤ z) (hu : x < (z+1)^8) :
    Real.log x ≤ z := by
  have hz' : (64:ℝ) ≤ z := by exact_mod_cast hz
  have hp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl := Real.log_le_log hp (show (x:ℝ) ≤ ((z:ℝ)+1)^8 by exact_mod_cast hu.le)
  rw [Real.log_pow] at hl
  have ha := Real.log_le_sub_one_of_pos (by positivity : 0 < ((z:ℝ)+1)/2^6)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at ha
  have h₂ := Real.log_two_lt_d9
  norm_num at ha hl
  linarith

lemma error_budget {x m z : ℕ} (hm : 0 < m) (hx : 1 < x) (hz : 64*m ≤ z)
    (hl : z^8 ≤ x) (hu : x < (z+1)^8) :
    2*((z:ℝ)^2*(z^4+z) + ((x:ℝ)/(z:ℝ)^2 + Nat.sqrt (2*x))) + (z:ℝ)^6 ≤
      (9/64:ℝ) * x / m / Real.log x := by
  have hz0 : 64 ≤ z := by omega
  have hz1 : (64:ℝ) ≤ z := by exact_mod_cast hz0
  have hz2 : (0:ℝ) < z := by linarith
  have hz3 : (64:ℝ)*m ≤ z := by exact_mod_cast hz
  have hl' : (z:ℝ)^8 ≤ x := by exact_mod_cast hl
  have hlog := Real.log_pos (by exact_mod_cast hx : (1:ℝ) < x)
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hs : (Nat.sqrt (2*x):ℝ) ≤ (x:ℝ)/(z:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (Nat.sqrt (2*x):ℝ)^2 ≤ 2*(x:ℝ) := by
      exact_mod_cast Nat.sqrt_le' (2*x)
    have hz4 : 2*(z:ℝ)^4 ≤ x := by
      calc
        _ ≤ (z:ℝ)^4 * (z:ℝ)^4 := by
          have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hz1 4
          gcongr
          linarith
        _ = (z:ℝ)^8 := by ring
        _ ≤ _ := hl'
    have hsq' : ((Nat.sqrt (2*x):ℝ) * (z:ℝ)^2)^2 ≤ (x:ℝ)^2 := by
      calc
        _ = (Nat.sqrt (2*x):ℝ)^2*(z:ℝ)^4 := by ring
        _ ≤ 2*(x:ℝ)*(z:ℝ)^4 := by gcongr
        _ = (x:ℝ)*(2*(z:ℝ)^4) := by ring
        _ ≤ _ := by rw [_root_.sq]; gcongr
    exact le_of_sq_le_sq hsq' (by positivity)
  have h₁ : (z:ℝ)^6 ≤ (x:ℝ)/(z:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact hl'
  have h₂ : (z:ℝ)^3 ≤ (z:ℝ)^6 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have h₄ : 64*(m:ℝ)*Real.log x ≤ (z:ℝ)^2 := by
    rw [_root_.sq]
    exact mul_le_mul hz3 (root_log hx hz0 hu) hlog.le hz2.le
  calc
    _ ≤ 9 * (x:ℝ)/(z:ℝ)^2 := by
      rw [mul_div_assoc]
      linarith only [h₁,h₂,hs]
    _ ≤ _ := by
      field_simp
      linarith

lemma large_avoid {x m z a : ℕ} {C : ℝ} (hm : 0 < m) (hx : 1 < x) (hz : 64*m ≤ z)
    (hl : z^8 ≤ x) (hu : x < (z+1)^8) (hc : 0 ≤ C) (ctrl : Controls x m z C)
    (t : ℕ) (F : Finset ℕ) (hf : F.card ≤ z^6)
    (hp : (C/64 + 9/64) * x / (m:ℝ) / Real.log x < ((pool x m a).card:ℝ)) :
    ∃ y ∈ pool x m a, y ∉ F ∧ Avoid x m y t := by
  refine choose_outside t F (combined hc hx (by omega) ctrl a) ?_
  have he := error_budget hm hx hz hl hu
  have hF : (F.card:ℝ) ≤ (z:ℝ)^6 := by exact_mod_cast hf
  have hsplit : (C/64 + 9/64) * x / (m:ℝ) / Real.log x =
      2 * (C*x/m/Real.log x/128) + 9/64*x/m/Real.log x := by ring
  rw [hsplit] at hp
  linarith only [hp,he,hF]

end PrimeLaw.Sift
