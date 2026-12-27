import JScale
import JLoss

open Finset Real Filter PrimePairSieve
noncomputable section
namespace ShiftBatch

def radius (n : ℕ) := ⌊(n:ℝ)^(1/48:ℝ)⌋₊

lemma radii : ∀ᶠ n : ℕ in atTop, 60 ≤ n ∧ 4 ≤ log n ∧ 1 < radius n ∧
    6*radius n ≤ n ∧ radius n ^ 48 ≤ n ∧ log n ≤ 96*log (radius n) := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/48:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/48)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 60,hr.eventually_ge_atTop 6,hl.eventually_ge_atTop 4]
     with n hn ht hp
  have hz : 6 ≤ radius n := Nat.le_floor (by simpa using ht)
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hz0 : 0 < (radius n:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : ((n:ℝ)^(1/48:ℝ))^48 = n := by
    rw [← rpow_natCast,← rpow_mul hn0.le]
    norm_num
  have hs : radius n ^ 48 ≤ n := by
    have hh : (radius n:ℝ) ≤ (n:ℝ)^(1/48:ℝ) := Nat.floor_le (by positivity)
    have ha := pow_le_pow_left₀ hz0.le hh 48
    rw [he] at ha
    exact_mod_cast ha
  have hy := pow_le_pow_right₀ (show 1 ≤ radius n by omega) (show 2 ≤ 48 by norm_num)
  refine ⟨hn,hp,by omega,le_trans ?_ (hy.trans hs),hs,?_⟩
  · nlinarith
  have hu : (n:ℝ)^(1/48:ℝ) ≤ (radius n:ℝ)^2 := by
    have h := Nat.lt_floor_add_one ((n:ℝ)^(1/48:ℝ))
    have hf : (6:ℝ) ≤ radius n := by exact_mod_cast hz
    unfold radius at *
    nlinarith
  have hc := log_le_log (by positivity) hu
  rw [log_rpow hn0,log_pow,Nat.cast_ofNat] at hc
  linarith

lemma overhead_small :
    ∀ᶠ n : ℕ in atTop, 4*96^3*(overhead n)^3*64 ≤ twins*log n := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let A : ℝ := 4*96^3*64*(exp 10)^3*18^6
  have ha : 0 < A := by unfold A; positivity
  have ht := twins_pos
  have hb := (isLittleO_log_rpow_rpow_atTop 6 (show (0:ℝ)<1 by norm_num)).bound
    (show 0 < twins/A by positivity)
  filter_upwards [hl.eventually hb,hl.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hl).eventually_ge_atTop 1] with n he hp hP
  change 1 ≤ log (log n) at hP
  simp only [rpow_one,Real.rpow_ofNat,norm_pow, Real.norm_of_nonneg (show 0 ≤ log (log n) by linarith),
    Real.norm_of_nonneg (show 0 ≤ log n by linarith)] at he
  have hh : A * (log (log n))^6 ≤ twins*log n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha] at he
    linarith
  apply le_trans _ hh
  have h6 := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(1+8*log (log n)))
    (by linarith : 2*(1+8*log (log n)) ≤ 18*log (log n)) 6
  unfold overhead A
  linarith only [mul_le_mul_of_nonneg_right h6 (show (0:ℝ) ≤ (exp 10)^3 by positivity)]

end ShiftBatch
