import Mathlib

open MeasureTheory Set Real
noncomputable section
namespace Bank

/-- The logarithmic loss on one fibre, including dimension one. -/
def cost (n : ℕ) := if n = 0 then (1 : ℝ) else Real.log ((n:ℝ)+1)/n

lemma cost_pos (n : ℕ) : 0 < cost n := by
  by_cases h : n=0
  · simp [cost,h]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  simpa [cost,h] using div_pos (Real.log_pos (by linarith : (1:ℝ)<n+1)) hn

lemma reciprocal {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ t in (0:ℝ)..s, ((n:ℝ)*t+s)⁻¹) = cost n := by
  by_cases h : n=0
  · subst n
    simp [cost,hs.ne']
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) hn.ne' s,
    mul_zero,zero_add,integral_inv_of_pos hs (by positivity)]
  rw [show ((n:ℝ)*s+s)/s=n+1 by field_simp]
  simp [cost,h,smul_eq_mul,div_eq_inv_mul]

/-- Maynard's slice estimate by completing a square. -/
lemma fibre {s : ℝ} (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ t, g t ≠ 0 → 0 < t ∧ t < s) :
    (∫ t : ℝ, g t)^2 ≤ cost n * ∫ t : ℝ, (n*t+s)*(g t)^2 := by
  by_cases hs : 0 < s
  case neg =>
    have he : g = fun _ => 0 := by
      funext t
      by_contra h
      exact hs (lt_trans (hsupp t h).1 (hsupp t h).2)
    simp [he]
  let w : ℝ → ℝ := fun t => n*t+s
  have hw : Continuous w := by unfold w; fun_prop
  have hp : ∀ t ∈ Icc 0 s, 0 < w t :=
    fun t ht => add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) ht.1) hs
  have hi : IntervalIntegrable (fun t => (w t)⁻¹) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.le]
    exact hw.continuousOn.inv₀ (fun t ht => (hp t ht).ne')
  have heq (f : ℝ → ℝ) (h : ∀ t, g t = 0 → f t = 0) :
      (∫ t, f t) = ∫ t in (0:ℝ)..s, f t := by
    rw [intervalIntegral.integral_of_le hs.le]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply h
    by_contra hv
    exact ht ⟨(hsupp t hv).1,(hsupp t hv).2.le⟩
  rw [heq g (fun _ h => h),heq (fun t => w t * g t ^ 2) (by intro t ht; simp [ht])]
  let a := ∫ t in (0:ℝ)..s, g t
  let r := a / cost n
  have hc := cost_pos n
  have hj : IntervalIntegrable (fun t => w t * g t ^ 2) volume 0 s :=
    (hw.mul (hg.pow 2)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hs.le
    ((hg.intervalIntegrable 0 s).const_mul (2*r))
    (hj.add (hi.const_mul (r^2))) (by
      intro t ht
      have h' := hp t ht
      have he := sq_nonneg (w t * g t - r)
      change 2*r*g t ≤ w t*g t^2 + r^2*(w t)⁻¹
      field_simp
      nlinarith)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hj (hi.const_mul (r^2)),
    intervalIntegral.integral_const_mul (r^2),reciprocal hs n] at h
  change 2*r*a ≤ _ at h
  change a^2 ≤ _
  unfold r at h
  field_simp at h
  nlinarith

end Bank
