import KFinite

namespace Kimberling
noncomputable section

open MeasureTheory Filter intervalIntegral
open scoped Topology

variable (S : System)

def truncated : ℝ → ℝ := (Set.Ioi 0).indicator (profile S)

def forcing (z : ℂ) (t : ℝ) : ℂ :=
  ((truncated S t + truncated S (t - Real.log 2) +
    truncated S (t - Real.log 3) : ℝ) : ℂ) * weight z t

def transform (z : ℂ) (T : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..T, forcing S z t

theorem truncated_int (a b : ℝ) : IntervalIntegrable (truncated S) volume a b :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
    (profile_integrable S a b)).indicator measurableSet_Ioi)

theorem zero_edge (z : ℂ) {h : ℝ} (hh : 0 ≤ h) :
    edge (truncated S) z h 0 = 0 := by
  unfold edge
  have he : (∫ t in (0-h)..(0:ℝ), (truncated S t : ℂ) * weight z t) =
      ∫ _ in (0-h)..(0:ℝ), (0:ℂ) := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [truncated, not_lt.mpr ht.2]
  rw [he]
  simp

theorem full_edge (z : ℂ) {h T : ℝ} (hh : 0 ≤ h) (hT : h < T) :
    edge (truncated S) z h T = edge (profile S) z h T := by
  unfold edge
  congr 1
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith)] at ht
  have h : 0 < t := by linarith [ht.1]
  simp [truncated,h]

theorem transform_eq {z : ℂ} (hz : Witness S z) {T : ℝ} (hT : Real.log 3 < T) :
    transform S z T = -boundary (profile S) z (Real.log 2) (Real.log 3) T := by
  have hp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hq : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hh := boundary_diff (truncated_int S) z (Real.log 2) (Real.log 3) 0 T hz.2.1
  change _ = transform S z T at hh
  rw [← hh]
  unfold boundary
  rw [zero_edge S z hp, zero_edge S z (hp.trans hq),
    full_edge S z hp (hq.trans_lt hT),full_edge S z (hp.trans hq) hT,add_zero,zero_sub]

theorem transform_bound {z : ℂ} (hz : Witness S z) {T U : ℝ}
    (hT : Real.log 960000 ≤ T) (hU : T ≤ U) :
    z.re * dist (transform S z T) (transform S z U) ≤ 9 * Real.exp (-z.re*T) := by
  have h0 : Real.log 3 < T := lt_of_lt_of_le
    (Real.log_lt_log (by norm_num) (by norm_num)) hT
  rw [transform_eq S hz h0, transform_eq S hz (h0.trans_le hU), dist_neg_neg, dist_eq_norm,
    boundary_diff (profile_integrable S) z _ _ T U hz.2.1]
  have ht : 0 ≤ T := le_trans (Real.log_nonneg (by norm_num)) hT
  exact (integral_bound
    (fun t => profile S t + profile S (t-Real.log 2) + profile S (t-Real.log 3))
    z T U 9 hz.1 hU fun t ht' => profile_delay S t (ht.trans ht'.1.le)).trans
      (by linarith [Real.exp_pos (-z.re*U)])

theorem transform_limit {z : ℂ} (hz : Witness S z) :
    ∃ L : ℂ, Tendsto (transform S z) atTop (𝓝 L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  have ho : 0 < z.re := hz.1
  have hh : Tendsto (fun T : ℝ => Real.exp (-z.re*T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (show Tendsto (fun T : ℝ => z.re*T) atTop atTop from tendsto_id.const_mul_atTop ho)
  have hsmall : ∀ᶠ T : ℝ in atTop,
      Real.log 960000 ≤ T ∧ Real.exp (-z.re*T) < z.re * ε / 9 :=
    (eventually_ge_atTop _).and (hh.eventually (gt_mem_nhds (by positivity)))
  let s := {T : ℝ | Real.log 960000 ≤ T ∧ Real.exp (-z.re*T) < z.re * ε / 9}
  have hn : ∀ x ∈ s, ∀ y, x ≤ y → dist (transform S z x) (transform S z y) < ε := by
    intro x hx y hxy
    apply lt_of_mul_lt_mul_left _ ho.le
    have hb := transform_bound S hz hx.1 hxy
    linarith [hx.2]
  refine ⟨transform S z '' s, image_mem_map hsmall, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rcases le_total x y with h | h
  · exact hn x hx y h
  · rw [dist_comm]; exact hn y hy x h

theorem residue_seed {z : ℂ} (hf : FiniteWitness S z) :
    ∃ L : ℂ, Tendsto (transform S z) atTop (𝓝 L) ∧
      3 * Real.exp (-z.re * Real.log 960000) ≤ z.re * ‖L‖ ∧ L ≠ 0 := by
  have hz := witness_of_finite S hf
  obtain ⟨L,hL⟩ := transform_limit S hz
  have hp : Real.log 3 < Real.log 960000 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have he : ∀ᶠ T : ℝ in atTop, 3 * Real.exp (-z.re * Real.log 960000) ≤
      z.re * ‖transform S z T‖ := by
    filter_upwards [eventually_ge_atTop (Real.log 960000)] with T hT
    have hb := transform_bound S hz (le_refl (Real.log 960000)) hT
    have h1 := norm_sub_norm_le (transform S z (Real.log 960000)) (transform S z T)
    rw [← dist_eq_norm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hz.1.le
    rw [transform_eq S hz hp, norm_neg] at h2
    rw [transform_eq S hz hp] at hb
    linarith [hz.2.2]
  have h3 := ge_of_tendsto (tendsto_const_nhds.mul hL.norm) he
  refine ⟨L,hL,h3,?_⟩
  intro h
  rw [h,norm_zero,mul_zero] at h3
  linarith [Real.exp_pos (-z.re * Real.log 960000)]

#print axioms transform_limit
#print axioms residue_seed
#print axioms transform_eq
#print axioms transform_bound
end
end Kimberling
