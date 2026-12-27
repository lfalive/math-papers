import KKernel

namespace Kimberling

open MeasureTheory intervalIntegral
noncomputable section

variable {u : ℝ → ℝ}

theorem edge_diff (hu : ∀ a b, IntervalIntegrable u volume a b) (z : ℂ) (h a b : ℝ) :
    edge u z h a - edge u z h b =
    (∫ t in a..b, (u (t-h) : ℂ) * weight z t) -
      weight z h * (∫ t in a..b, (u t : ℂ) * weight z t) := by
  let f := fun t : ℝ => (u t : ℂ) * weight z t
  have hf (x y : ℝ) : IntervalIntegrable f volume x y :=
    weighted_integrable u z x y (hu x y)
  have shift : (∫ t in a..b, (u (t-h) : ℂ) * weight z t) =
      weight z h * ∫ t in (a-h)..(b-h), f t := by
    rw [← intervalIntegral.integral_comp_sub_right,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have e : weight z (t-h) * weight z h = weight z t := by
      rw [← weight_add,sub_add_cancel]
    dsimp [f]
    linear_combination -(u (t-h) : ℂ) * e
  rw [shift]
  unfold edge
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hf (a-h) a) (hf a b)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hf (a-h) (b-h)) (hf (b-h) b)
  dsimp [f] at *
  linear_combination weight z h * (e1 - e2)

theorem boundary_diff (hu : ∀ a b, IntervalIntegrable u volume a b) (z : ℂ) (p q a b : ℝ)
    (hroot : weight z p + weight z q = -1) :
    boundary u z p q a - boundary u z p q b =
      ∫ t in a..b, ((u t + u (t-p) + u (t-q) : ℝ) : ℂ) * weight z t := by
  have sh (h : ℝ) : IntervalIntegrable (fun t => u (t-h)) volume a b := by
    simpa only [sub_add_cancel] using (hu (a-h) (b-h)).comp_sub_right h
  have f := weighted_integrable u z a b (hu a b)
  have g := weighted_integrable _ z a b (sh p)
  have h := weighted_integrable _ z a b (sh q)
  unfold boundary
  rw [add_sub_add_comm,edge_diff hu,edge_diff hu]
  simp only [Complex.ofReal_add,add_mul]
  rw [intervalIntegral.integral_add (f.add g) h,intervalIntegral.integral_add f g]
  linear_combination -(∫ t in a..b, (u t : ℂ) * weight z t) * hroot

def Certificate (u : ℝ → ℝ) (z : ℂ) (p q a : ℝ) : Prop :=
  0 < z.re ∧ weight z p + weight z q = -1 ∧
    12 * Real.exp (-z.re*a) < z.re * ‖boundary u z p q a‖

theorem large_on_every_scale (hu : ∀ a b, IntervalIntegrable u volume a b)
    {z : ℂ} {p q a : ℝ} (hp : 0 ≤ p) (hq : p ≤ q)
    (hc : Certificate u z p q a)
    (he : ∀ t, a ≤ t → |u t + u (t-p) + u (t-q)| ≤ 9) (b : ℝ) (hb : a ≤ b) :
    ∃ t ∈ Set.Ioc (b-q) b, 3 * Real.exp (z.re*(b-a)) < |u t| := by
  obtain ⟨hz,hroot,h0⟩ := hc
  have h1 : z.re * ‖boundary u z p q a - boundary u z p q b‖ ≤
      9 * (Real.exp (-z.re*a) - Real.exp (-z.re*b)) := by
    rw [boundary_diff hu z p q a b hroot]
    exact integral_bound (fun t => u t + u (t-p) + u (t-q)) z a b 9 hz hb
      fun t ht => he t ht.1.le
  by_contra! hn
  have h2 := boundary_bound u z p q b _ hz hp hq (by positivity) hroot hn
  have we : 3 * Real.exp (z.re*(b-a)) * Real.exp (-z.re*b) = 3 * Real.exp (-z.re*a) := by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [we] at h2
  have ht := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (boundary u z p q a) (boundary u z p q b)) hz.le
  linarith [Real.exp_pos (-z.re*b)]

theorem both_signs (hu : ∀ a b, IntervalIntegrable u volume a b)
    {z : ℂ} {p q a : ℝ} (hp : 0 ≤ p) (hq : p ≤ q)
    (hc : Certificate u z p q a)
    (he : ∀ t, a ≤ t → |u t + u (t-p) + u (t-q)| ≤ 9) (b : ℝ) (hb : a ≤ b-q)
    (hR : 9 ≤ Real.exp (z.re*(b-a))) :
    (∃ t ∈ Set.Ioc (b-q-q) b, Real.exp (z.re*(b-a)) ≤ u t) ∧
    (∃ t ∈ Set.Ioc (b-q-q) b, u t ≤ -Real.exp (z.re*(b-a))) := by
  obtain ⟨t,ht,hg⟩ := large_on_every_scale hu hp hq hc he b (by linarith)
  have ht' : t ∈ Set.Ioc (b-q-q) b := ⟨by linarith [ht.1],ht.2⟩
  have htp : t-p ∈ Set.Ioc (b-q-q) b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htq : t-q ∈ Set.Ioc (b-q-q) b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨l,h⟩ := abs_le.mp (he t (hb.trans ht.1.le))
  rcases lt_abs.mp hg with h'|h'
  · refine ⟨⟨t,ht',by linarith⟩,?_⟩
    by_cases hyp : u (t-p) ≤ -Real.exp (z.re*(b-a))
    · exact ⟨_,htp,hyp⟩
    exact ⟨_,htq,by linarith⟩
  · refine ⟨?_,⟨t,ht',by linarith⟩⟩
    by_cases hyp : Real.exp (z.re*(b-a)) ≤ u (t-p)
    · exact ⟨_,htp,hyp⟩
    exact ⟨_,htq,by linarith⟩

#print axioms Kimberling.boundary_diff
#print axioms Kimberling.large_on_every_scale
#print axioms Kimberling.both_signs

end
end Kimberling
