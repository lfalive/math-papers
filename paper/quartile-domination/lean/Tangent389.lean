import Ledger389
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A rational certificate for all real logarithmic tangents.
An exponent r in {1,…,128} is used through the slope r/128. -/
open Finset
namespace WoW389.Grid
noncomputable section

def coefficient (r : ℕ) : ℝ := r / 128
def ceiling : ℝ := 271829/100000

theorem log_ceiling : 1 ≤ Real.log ceiling := by
  have h1 : 0 < ceiling := by unfold ceiling; norm_num
  rw [Real.le_log_iff_exp_le h1]
  exact Real.exp_one_lt_d9.le.trans (by norm_num [ceiling])

theorem exponent_log {x y : ℝ} (_hx : 0 < x) (hy : 0 < y) {r : ℕ}
    (h : y ^ 128 ≤ x ^ r) :
    Real.log y ≤ coefficient r * Real.log x := by
  have hh := Real.log_le_log (pow_pos hy _) h
  rw [Real.log_pow,Real.log_pow] at hh
  unfold coefficient
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem ratio_log {a R : ℝ} {r : ℕ} (ha : 0 < a) (hR : 0 < R)
    (hr : 0 < r) (hr' : r ≤ 128)
    (h : coefficient r ^ r * ceiling ^ (128-r) ≤ R ^ r * a ^ (128-r)) :
    (1-coefficient r) * (1-Real.log a) ≤
      coefficient r * (Real.log R - Real.log (coefficient r)) := by
  have hc : 0 < coefficient r := by unfold coefficient; positivity
  have he : 0 < ceiling := by unfold ceiling; norm_num
  have hh := Real.log_le_log (mul_pos (pow_pos hc _) (pow_pos he _)) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub hr'] at hh
  have h0 : (r:ℝ) ≤ 128 := by exact_mod_cast hr'
  have hl := mul_le_mul_of_nonneg_left log_ceiling (sub_nonneg.mpr h0)
  norm_num only [Nat.cast_ofNat] at hh
  unfold coefficient at *
  linarith only [hh,hl]

theorem scalar_tangent {a R P Q : ℝ} {r : ℕ} (ha : 0 < a) (hR : 0 < R)
    (hP : 0 < P) (hQ : 0 < Q) (hr : 0 < r) (hr' : r ≤ 128)
    (h : coefficient r ^ r * ceiling ^ (128-r) ≤ R ^ r * a ^ (128-r))
    (hpq : Q ^ 128 ≤ P ^ r) :
    a * (1 + Real.log Q - Real.log a) ≤ R * P := by
  let c := coefficient r
  have hc : 0 < c := by unfold c coefficient; positivity
  have h1 := exponent_log hP hQ hpq
  have h2 := ratio_log ha hR hr hr' h
  have h3 := Real.log_le_sub_one_of_pos (show 0 < R * P / (a * c) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hR.ne' hP.ne',
      Real.log_mul ha.ne' hc.ne',le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 ha.le
  have h5 := mul_le_mul_of_nonneg_left h2 ha.le
  unfold c at h3
  linarith only [h3,h4,h5]

theorem unit_tangent {a : ℝ} (ha : 0 < a) : a * (1 - Real.log a) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv,le_sub_iff_add_le,← one_div,le_div_iff₀ ha] at h
  linarith only [h]

structure Lens where
  bonus : ℝ
  exponent : ℕ
  ratio : ℝ
  gain : ℝ

structure Legal (t d : ℕ) (a : ℝ) (L : Lens) : Prop where
  paid : Bonus t d L.bonus
  exp_lo : 0 < L.exponent
  exp_hi : L.exponent ≤ 128
  ratio_pos : 0 < L.ratio
  gain_pos : 0 < L.gain
  gate : L.ratio * nearProb t d ≤ boosted t d L.bonus
  lifted : L.gain ^ 128 ≤ nearProb t d ^ L.exponent
  tangent : coefficient L.exponent ^ L.exponent * ceiling ^ (128-L.exponent) ≤
    L.ratio ^ L.exponent * a ^ (128-L.exponent)

set_option maxRecDepth 4096 in
theorem Legal.near {t d : ℕ} {a : ℝ} {L : Lens} (h : Legal t d a L) (ht : t ≤ 700) :
    0 < nearProb t d := by
  refine lt_of_le_of_ne (near_mem ht d).1 ?_
  intro e
  have h1 := h.lifted
  rw [← e,zero_pow h.exp_lo.ne'] at h1
  have hx : 0 < L.gain ^ (128:ℕ) := pow_pos h.gain_pos _
  exact (not_lt_of_ge h1) hx

theorem Legal.gain_bound {t d : ℕ} {a : ℝ} {L : Lens} (h : Legal t d a L) (ht : t ≤ 700) :
    L.gain ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (n := 128) (by norm_num) (by norm_num)
  rw [one_pow]
  exact h.lifted.trans (pow_le_one₀ (h.near ht).le (near_mem ht d).2)

#print axioms scalar_tangent
end
end WoW389.Grid
