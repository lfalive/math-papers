import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
namespace SidonLists.RankPenalty

open Real

/-- The tangent line to the joint first-order variance envelope in Rank19. -/
theorem tangent {W q u : ℝ} (hW : 0 ≤ W) (hq : 0 ≤ q) (hu : 0 < u) :
    2*√(W*q) - 2*q^2 ≤ 2*√(W*u) - 2*u^2 +
      (√(W/u) - 4*u)*(q-u) := by
  let x := √(W/u)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x^2 * u = W := by
    unfold x
    rw [Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hu.ne'
  have hxu : √(W*u) = x*u := by
    have hh : (x*u)^2 = W*u := by rw [mul_pow, sq u, ← mul_assoc, he]
    rw [← hh,Real.sqrt_sq (by positivity)]
  have hh : 2 * √(W*q) ≤ x * (q+u) := by
    have e : (x*(q+u))^2 - (2 * √(W*q))^2 = (x*(q-u))^2 := by
      rw [mul_pow (2:ℝ), Real.sq_sqrt (by positivity)]
      calc
        _ = (x*(q+u))^2 - 2^2*(x^2*u*q) := by rw [he]
        _ = _ := by ring
    nlinarith only [e, sq_nonneg (x*(q-u)), show 0 ≤ x*(q+u) by positivity]
  rw [hxu]
  change 2*√(W*q) - 2*q^2 ≤ 2*(x*u) - 2*u^2 + (x-4*u)*(q-u)
  nlinarith only [hh, sq_nonneg (q-u)]

lemma paid {f t J c Δ : ℝ} (hf : 0 ≤ f) (ht : 0 ≤ t) (hj : 0 ≤ J)
    (hd : 0 ≤ Δ) (hcap : t ≤ J + c*Δ) (hs : f*c^2 ≤ 4*J) :
    √(f*t) ≤ √(f*J) + Δ := by
  have hfc : f*c ≤ 2*√(f*J) := by
    have h : (f*c)^2 ≤ (2*√(f*J))^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hs hf]
    nlinarith only [h, Real.sqrt_nonneg (f*J)]
  have h : (√(f*t))^2 ≤ (√(f*J)+Δ)^2 := by
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hcap hf,
      mul_le_mul_of_nonneg_right hfc hd, sq_nonneg Δ]
  nlinarith only [h, show 0 ≤ √(f*J)+Δ by positivity]

/-- The reported mean plus the two orthogonal errors can be evaluated
    at the upper mean Q and a clipped first-order mass min t J. -/
theorem clip {q Q f h t J c U : ℝ} (hq : q ≤ Q) (hf : 0 ≤ f)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hj : 0 ≤ J) (hcap : t ≤ J+c*(Q-q))
    (hs : f*c^2 ≤ 4*J) :
    q + √(f*t) + √(h*(U-t)) ≤
      Q + √(f*min t J) + √(h*(U-min t J)) := by
  rcases le_total t J with hle | hle
  · rw [min_eq_left hle]
    exact add_le_add (add_le_add hq le_rfl) le_rfl
  rw [min_eq_right hle]
  have h₁ := paid hf ht hj (sub_nonneg.mpr hq) hcap hs
  have h₂ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_left hle U) hh)
  linarith only [h₁,h₂]

/-- The capped Cauchy bound in Joint.md, below the stationary point.
    The same square-root increment estimate suffices with slope 2*C. -/
theorem capped {μ C B v : ℝ} (hv : 0 ≤ v) (hμ : μ ≤ C)
    (hb : μ^2 ≤ B) (hc : (1+v)*C^2 ≤ B) :
    μ + √(v*(B-μ^2)) ≤ C + √(v*(B-C^2)) := by
  have hJ : 0 ≤ B-C^2 := by
    nlinarith only [hc, mul_nonneg hv (sq_nonneg C)]
  have hcap : B-μ^2 ≤ B-C^2 + (2*C)*(C-μ) := by
    nlinarith only [sq_nonneg (C-μ)]
  have hs : v*(2*C)^2 ≤ 4*(B-C^2) := by
    nlinarith only [hc]
  linarith only [paid hv (sub_nonneg.mpr hb) hJ (sub_nonneg.mpr hμ) hcap hs]

/-- The unrestricted Cauchy bound in Joint.md. -/
theorem unrestricted {μ B v : ℝ} (hv : 0 ≤ v) (hb : μ^2 ≤ B) :
    μ + √(v*(B-μ^2)) ≤ √((1+v)*B) := by
  have hB : 0 ≤ B := le_trans (sq_nonneg μ) hb
  have hm : 0 ≤ B-μ^2 := sub_nonneg.mpr hb
  have h : (μ + √(v*(B-μ^2)))^2 ≤ (√((1+v)*B))^2 := by
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity),
      Real.sqrt_mul hv]
    have hh := sq_nonneg (μ*√v - √(B-μ^2))
    rw [sub_sq, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hm] at hh
    linarith only [hh]
  nlinarith only [h,Real.sqrt_nonneg ((1+v)*B)]

open Finset

/-- Weighted cubic-moment step of Rank19. The index includes the event,
    the choice of one of its two old coordinates, and its sampled value.
    z is the one-coordinate conditional mean and m the event mean.
    Their weighted means must agree. -/
theorem cubic {ι : Type*} (s : Finset ι) (p z m : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (h1 : ∑ i ∈ s, p i = 1) {q W : ℝ}
    (ha : ∑ i ∈ s, p i*z i = q) (hb : ∑ i ∈ s, p i*m i = q)
    (hw : ∑ i ∈ s, p i*(z i)^3 ≤ W) :
    2*(∑ i ∈ s, p i*((z i)^2-(m i)^2)) ≤ 2*√(W*q)-2*q^2 := by
  have hn : ∀ i ∈ s, 0 ≤ p i*z i := fun i hi => mul_nonneg (hp i hi) (hz i hi)
  have hq : 0 ≤ q := ha ▸ sum_nonneg hn
  have hv := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => p i*(z i)^2) (f := fun i => p i*(z i)^3)
    (fun i hi => mul_nonneg (hp i hi) (pow_nonneg (hz i hi) 3))
    hn (fun i _ => le_of_eq (by ring))
  have hm := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => p i*m i) (g := fun i => p i*(m i)^2)
    hp (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  rw [ha] at hv
  rw [h1, one_mul, hb] at hm
  have ht := Real.le_sqrt_of_sq_le (hv.trans (mul_le_mul_of_nonneg_right hw hq))
  simp_rw [mul_sub (p _) _ _, sum_sub_distrib]
  linarith only [ht,hm]

/-- Outward rounding in the negative-slope branch of Rank19.envelope.
    The upper slope estimate is used from u to Q, the lower one from Q
    back to q. No inequality between u and q is needed. -/
theorem rounded {W q u Q lo hi root : ℝ} (hW : 0 ≤ W) (hq : 0 ≤ q)
    (hu : 0 < u) (huQ : u ≤ Q) (hqQ : q ≤ Q)
    (hl : lo ≤ √(W/u)) (hh : √(W/u) ≤ hi) (hr : √(W*u) ≤ root) :
    2*√(W*q) - 2*q^2 ≤ (2*root - 2*u^2 - (4*u-hi)*(Q-u)) +
      (4*u-lo)*(Q-q) := by
  linarith only [tangent hW hq hu, hr,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr huQ),
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hqQ)]

/-- Fallback bound when the slope condition needed by clip is unavailable.
    r can be an upper approximation to (W/16)^(2/3). -/
theorem global_bound {W q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hw : (W/16)^2 ≤ r^3) : 2*√(W*q) - 2*q^2 ≤ 6*r := by
  let x := √r
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x^2 = r := Real.sq_sqrt hr
  have h3 : (x^3)^2 = r^3 := by rw [← he];ring
  have ht : W ≤ 16*x^3 := by
    nlinarith only [hw, h3, show 0 ≤ x^3 by positivity]
  have h : W*q ≤ (2*x*(q+x))^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht hq, sq_nonneg (2*x*(q-x))]
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity)] at hs
  nlinarith only [hs, he, sq_nonneg (q-x)]

/-- Both branches of the two-coordinate error bound in Progress20.step,
    reduced to the same scalar estimate as the joint pair cost. -/
theorem split_bound {f h t U J : ℝ} (hf : 0 ≤ f) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (htU : t ≤ U) (htJ : t ≤ J) :
    √(f*t) + √(h*(U-t)) ≤
      if U*f ≤ J*(f+h) then √((f+h)*U) else √(f*J) + √(h*(U-J)) := by
  have hU := ht.trans htU
  have hJ := ht.trans htJ
  rcases hf.eq_or_lt with heq | hpos
  · subst f
    rw [ite_eq_left (by simpa using mul_nonneg hJ hh)]
    simp only [zero_mul, Real.sqrt_zero, zero_add]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_self U ht) hh)
  have factor (x : ℝ) (hx : 0 ≤ x) :
      h / f * (f*U - (√(f*x))^2) = h*(U-x) := by
    rw [Real.sq_sqrt (by positivity), ← mul_sub, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  have hscale (x : ℝ) : (1+h/f)*(f*x) = (f+h)*x := by
    rw [← mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  have hb : (√(f*t))^2 ≤ f*U := by
    rw [Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left htU hf
  have hv := div_nonneg hh hf
  split
  · have hu := unrestricted hv hb
    rw [factor t ht, hscale] at hu
    exact hu
  · next hn =>
    have hc : (1+h/f)*(√(f*J))^2 ≤ f*U := by
      rw [Real.sq_sqrt (by positivity), hscale]
      linarith only [hn]
    have hμ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htJ hf)
    have hu := capped hv hμ hb hc
    rw [factor t ht, factor J hJ] at hu
    exact hu

end SidonLists.RankPenalty
#print axioms SidonLists.RankPenalty.tangent
#print axioms SidonLists.RankPenalty.clip
#print axioms SidonLists.RankPenalty.capped
#print axioms SidonLists.RankPenalty.unrestricted
#print axioms SidonLists.RankPenalty.cubic
#print axioms SidonLists.RankPenalty.rounded
#print axioms SidonLists.RankPenalty.global_bound
#print axioms SidonLists.RankPenalty.split_bound
