import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separating the logarithmic frequencies of the two-delay equation.
The analytic inputs to the last two results are explicit. -/
namespace Kimberling.Spectrum
open Real
noncomputable section

structure Logs (a b : ℝ) : Prop where
  a_lo : 0.693 < a
  a_hi : a < 0.694
  b_lo : 1.098 < b
  b_hi : b < 1.099
  approx : |665*b-1054*a| < 0.000045

structure Phase (a b t : ℝ) (m n : ℤ) : Prop where
  odd1 : Odd m
  odd2 : Odd n
  energy : 0.57 * (a*t-(m:ℝ))^2 + 0.42 * (b*t-(n:ℝ))^2 ≤ 0.000001013

variable {a b t u : ℝ} {m n r s : ℤ}

lemma errors (h : Phase a b t m n) :
    |a*t-(m:ℝ)| < 0.002 ∧ |b*t-(n:ℝ)| < 0.002 := by
  obtain ⟨_,_,he⟩ := h
  constructor
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (b*t-(n:ℝ))]
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (a*t-(m:ℝ))]

lemma det (hL : Logs a b) (h : Phase a b t m n) :
    |b*(m:ℝ)-a*(n:ℝ)| < 0.0019 := by
  let e := a*t-(m:ℝ)
  let d := b*t-(n:ℝ)
  have hi : 0.42*b^2+0.57*a^2 ≤ (0.79:ℝ) := by
    have h1 := sq_le_sq' (by linarith [hL.a_lo] : -0.694 ≤ a) hL.a_hi.le
    have h2 := sq_le_sq' (by linarith [hL.b_lo] : -1.099 ≤ b) hL.b_hi.le
    linarith
  have he : 0.57 * e^2 + 0.42 * d^2 ≤ 0.000001013 := h.energy
  have hq := mul_le_mul he hi (by positivity) (by norm_num)
  have hd : (a*d-b*e)^2 < (0.0019:ℝ)^2 := by
    linarith only [hq,sq_nonneg (0.57*a*e+0.42*b*d)]
  rw [show b*(m:ℝ)-a*(n:ℝ) = a*d-b*e by unfold d e; ring]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hd (by norm_num))

lemma smallDet (hL : Logs a b) {m n : ℤ}
    (hm : |(m:ℝ)| < 359)
    (he : |b*(m:ℝ)-a*(n:ℝ)| < 0.0019) :
    |1054*m-665*n| < 2 := by
  have hq := mul_lt_mul_of_pos_left he (by norm_num : (0:ℝ) < 665)
  have hr := mul_le_mul hL.approx.le hm.le (abs_nonneg _) (by norm_num)
  have ht := abs_sub_le (665*(b*(m:ℝ)-a*(n:ℝ))) 0 ((665*b-1054*a)*m)
  rw [sub_zero,zero_sub,abs_neg,abs_mul 665,abs_of_pos (by norm_num : (0:ℝ)<665),
    abs_mul _ (m:ℝ)] at ht
  rw [show 665*(b*(m:ℝ)-a*(n:ℝ)) - (665*b-1054*a)*m =
        a*(1054*(m:ℝ)-665*(n:ℝ)) by ring,abs_mul,
        abs_of_pos (by linarith [hL.a_lo] : 0 < a)] at ht
  have hh : |1054*(m:ℝ)-665*(n:ℝ)| < 2 := by
    apply lt_of_mul_lt_mul_left _ (by linarith [hL.a_lo] : 0 ≤ a)
    linarith only [ht,hq,hr,hL.a_lo]
  exact_mod_cast hh

lemma arithmetic {m n : ℤ} (hm : |m| < 359) (hd : |1054*m-665*n| < 2) :
    m = 0 ∧ n = 0 ∨ m = 306 ∨ m = -306 := by
  rw [abs_lt] at hm hd
  have he : 485*m-306*n = 0 := by omega
  omega

theorem frequency (hL : Logs a b) (h : Phase a b t m n) :
    1620 < |Real.pi * t| := by
  by_contra! hc
  rw [abs_mul,abs_of_pos Real.pi_pos] at hc
  have hb : |t| ≤ 516 := by
    nlinarith [Real.pi_gt_d2,abs_nonneg t]
  have hm : |(m:ℝ)| < 359 := by
    have hx := mul_le_mul hL.a_hi.le hb (abs_nonneg t) (by norm_num)
    rw [← abs_of_pos (by linarith [hL.a_lo] : 0<a),← abs_mul] at hx
    rw [abs_le] at hx
    rw [abs_lt]
    obtain ⟨hy,hz⟩ := abs_lt.mp (errors h).1
    constructor <;> linarith
  have hj := arithmetic (show |m| < 359 by exact_mod_cast hm)
    (smallDet hL hm (det hL h))
  obtain ⟨i,hi⟩ := h.odd1
  omega

theorem separation (hL : Logs a b) (h : Phase a b t m n) (h' : Phase a b u r s)
    (hd : m ≠ r ∨ n ≠ s) :
    2770 < |Real.pi * t - Real.pi * u| := by
  by_contra! hc
  rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos] at hc
  have hb : |t-u| ≤ 881.8 := by nlinarith [Real.pi_gt_d6,abs_nonneg (t-u)]
  obtain ⟨i,hi⟩ := h.odd1
  obtain ⟨j,hj⟩ := h'.odd1
  obtain ⟨v,hv⟩ := h.odd2
  obtain ⟨w,hw⟩ := h'.odd2
  have hm : |((i-j:ℤ):ℝ)| < 306 := by
    have hx := mul_le_mul hL.a_hi.le hb (abs_nonneg (t-u)) (by norm_num)
    rw [← abs_of_pos (by linarith [hL.a_lo] : 0<a),← abs_mul,abs_le] at hx
    have hy := abs_lt.mp (errors h).1
    have hz := abs_lt.mp (errors h').1
    rw [hi] at hy
    rw [hj] at hz
    rw [abs_lt]
    push_cast at hy hz ⊢
    constructor <;> linarith only [hx,hy,hz]
  have he : |b*((i-j:ℤ):ℝ)-a*((v-w:ℤ):ℝ)| < 0.0019 := by
    have hy := abs_lt.mp (det hL h)
    have hz := abs_lt.mp (det hL h')
    rw [hi,hv] at hy
    rw [hj,hw] at hz
    rw [abs_lt]
    push_cast at hy hz ⊢
    constructor <;> linarith only [hy,hz]
  have hi' : |i-j| < 306 := by exact_mod_cast hm
  have hk := arithmetic (show |i-j| < 359 by omega) (smallDet hL (by linarith) he)
  rw [abs_lt] at hi'
  omega

#print axioms det
#print axioms smallDet
#print axioms frequency
#print axioms separation

lemma realLogs : Logs (Real.log 2) (Real.log 3) := by
  have ha := log_two_gt_d9
  have ha' := log_two_lt_d9
  have hb := log_three_gt_d9
  have hb' := log_three_lt_d9
  refine ⟨by linarith,by linarith,by linarith,by linarith,abs_lt.mpr ?_⟩
  constructor <;> linarith

lemma angle {x : ℝ} {j : ℤ} (ho : Odd j) (hx : |x-(j:ℝ)| ≤ 1) :
    2*(x-(j:ℝ))^2 ≤ 1+Real.cos (x*π) := by
  have h : |(x-(j:ℝ))*π| ≤ π := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact mul_le_of_le_one_left pi_pos.le hx
  have hv := cos_le_one_sub_mul_cos_sq h
  rw [show x*π = ((x-(j:ℝ))*π+π) + ((j-1)/2) * (2*π) by ring]
  obtain ⟨k,hk⟩ := ho
  have hk' : ((j:ℝ)-1)/2 = k := by rw [hk]; push_cast; ring
  rw [hk',cos_add_int_mul_two_pi,cos_add_pi]
  rw [show 2 / π^2 * ((x-(j:ℝ))*π)^2 = 2*(x-(j:ℝ))^2 by
    field_simp [pi_ne_zero]] at hv
  linarith

lemma expClose {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 0.000003) :
    Real.exp x ≤ 1+1.00001*x := by
  refine (exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith

lemma phaseOfRoot (hL : Logs a b) {w v e : ℝ} (hw : 0.57 ≤ w) (hv : 0.42 ≤ v)
    (hwv : w+v=1) (he : 0 ≤ e) (he' : e ≤ 0.0000023)
    (hm : Odd m) (hn : Odd n) (ha : |a*t-(m:ℝ)| ≤ 1) (hb : |b*t-(n:ℝ)| ≤ 1)
    (hzero : 1+w*Real.exp (a*e)*Real.cos (a*t*π)+
      v*Real.exp (b*e)*Real.cos (b*t*π) = 0) :
    Phase a b t m n := by
  have hw' : 0 ≤ w := by linarith
  have hv' : 0 ≤ v := by linarith
  have hu : a*e ≤ 0.694*0.0000023 :=
    mul_le_mul hL.a_hi.le he' he (by norm_num)
  have hu' : b*e ≤ 1.099*0.0000023 :=
    mul_le_mul hL.b_hi.le he' he (by norm_num)
  have ha0 := mul_nonneg (show 0 ≤ a by linarith [hL.a_lo]) he
  have hb0 := mul_nonneg (show 0 ≤ b by linarith [hL.b_lo]) he
  have ea := expClose ha0 (by linarith)
  have eb := expClose hb0 (by linarith)
  have mass : w*Real.exp (a*e)+v*Real.exp (b*e) ≤ 1+0.000002026 := by
    linarith only [hwv,hw,hv,mul_le_mul_of_nonneg_left hu hw',
      mul_le_mul_of_nonneg_left hu' hv',mul_le_mul_of_nonneg_left ea hw',
      mul_le_mul_of_nonneg_left eb hv']
  have ua : 0.57 ≤ w*Real.exp (a*e) := hw.trans
    (le_mul_of_one_le_right hw' (Real.one_le_exp_iff.mpr ha0))
  have ub : 0.42 ≤ v*Real.exp (b*e) := hv.trans
    (le_mul_of_one_le_right hv' (Real.one_le_exp_iff.mpr hb0))
  refine ⟨hm,hn,?_⟩
  linarith only [mass,hzero,mul_le_mul ua (angle hm ha) (by positivity) (by positivity),
    mul_le_mul ub (angle hn hb) (by positivity) (by positivity)]

#print axioms realLogs
#print axioms phaseOfRoot

end
end Kimberling.Spectrum
