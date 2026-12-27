import KEventual
import KModulus
import KFinite
import KExist

namespace Kimberling
open Filter Topology

variable (S : System)

def Segment (P : ℕ → ℝ → Prop) (l r span height : ℝ) : Prop :=
  ∃ i : ℕ, l ≤ i ∧ (i : ℝ) + span ≤ r ∧ ∀ k : ℕ, (k : ℝ) ≤ span → P (i+k) height

theorem finite_segments {Y α l r L W : ℝ} {z : ℂ} (hα : Balance α) (h : Witness S z)
    (hY : 2880000 ≤ Y) (hl : 1 ≤ l) (hL : 0 ≤ L)
    (hr : 31 ≤ (Y/960000)^z.re) (hw : W ≤ (Y/960000)^z.re/24)
    (hspan : L^α ≤ (Y/960000)^z.re/8088)
    (lo : 11*l + slack α Y (11*L) ≤ 2*Y/3)
    (hi : 6*Y + slack α Y (11*L) ≤ 11*r) :
    Segment (Above S) l r L W ∧ Segment (Below S) l r L W := by
  obtain ⟨⟨t,ht,hft⟩,⟨w,hw',hfw⟩⟩ := scale_signs S h hY (by linarith)
  obtain ⟨j,hj,hbelow⟩ := below_of_pos S hr hft
  have habove := above_of_neg S hr hfw
  have h1 := location S hα hY hw'
  have h2 := location S hα hY ht
  rw [hj,Nat.cast_add,Nat.cast_one] at h2
  unfold slack at lo hi
  have hs (k : ℕ) (hk : (k : ℝ) ≤ L) : (k : ℝ)^α ≤ (Y/960000)^z.re/8088 :=
    (Real.rpow_le_rpow (by positivity) hk hα.1.le).trans hspan
  constructor
  · refine ⟨count S.b ⌊w⌋₊+1,?_,?_,?_⟩
    · rw [Nat.cast_add,Nat.cast_one]; linarith
    · rw [Nat.cast_add,Nat.cast_one]; linarith
    · intro k hk
      exact (stable_sign S hα (by omega) hw (hs k hk)).1 habove
  · have hj1 : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ j by linarith)
    exact ⟨j,by linarith,by linarith,fun k hk => (stable_sign S hα hj1 hw (hs k hk)).2 hbelow⟩

def StrongBlocks (α s : ℝ) : Prop :=
  ∀ l : ℝ, 9 < l → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ M : ℝ in atTop,
      Segment (Above S) (M/l) M (c*M^(s/α)) (c*M^s) ∧
      Segment (Below S) (M/l) M (c*M^(s/α)) (c*M^s)

theorem strong_blocks {α : ℝ} {z : ℂ} (hα : Balance α) (h : Witness S z)
    (hz : z.re < α) : StrongBlocks S α z.re := by
  intro l hl
  have h0 : 0 < z.re := h.1
  have ha0 := hα.1
  have hl0 : 0 < l := by linarith
  obtain ⟨v,h1,h2⟩ := exists_between (show (33/2 : ℝ) / l < 11/6 by
    rw [div_lt_iff₀ hl0]; linarith)
  have hv : 0 < v := lt_trans (by positivity) h1
  have ha : 0 < 2*v/3 - 11/l := by
    rw [sub_pos,div_lt_iff₀ hl0]
    rw [div_lt_iff₀ hl0] at h1
    linarith
  have hb : 0 < 11 - 6*v := by linarith
  let d := (v/960000)^z.re
  let c := min (d/24) ((d/8088)^(1/α))
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ d/24 := min_le_left _ _
  have hc2 : c^α ≤ d/8088 := by
    have h' := Real.rpow_le_rpow hc.le (min_le_right (d/24) ((d/8088)^(1/α))) ha0.le
    rw [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ ha0.ne',Real.rpow_one] at h'
    exact h'
  have hlt : z.re/α < 1 := (div_lt_one ha0).mpr hz
  have he : Tendsto (fun M : ℝ => slack α (v*M) (11*(c*M^(z.re/α))) / M) atTop (𝓝 0) := by
    have h3 := (power_div_zero hα.2.1).const_mul (13*v^α)
    have h4 := tendsto_inv_atTop_zero.const_mul (22 : ℝ)
    have h5 := (power_div_zero hlt).const_mul (11*c)
    have hh := (h3.add h4).add h5
    simp only [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    dsimp [slack]
    rw [Real.mul_rpow hv.le hM.le]
    ring
  have ht : Tendsto (fun M : ℝ => v*M) atTop atTop :=
    tendsto_id.const_mul_atTop hv
  have hr : Tendsto (fun M : ℝ => (v*M/960000)^z.re) atTop atTop :=
    (tendsto_rpow_atTop h0).comp (ht.atTop_div_const (by norm_num : (0 : ℝ) < 960000))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop l,ht.eventually (eventually_ge_atTop 2880000),
    hr.eventually (eventually_ge_atTop 31),he.eventually (gt_mem_nhds ha),
    he.eventually (gt_mem_nhds hb)] with M hM hMl hY hR hlo hhi
  rw [div_lt_iff₀ hM] at hlo hhi
  apply finite_segments S hα h hY ((one_le_div hl0).mpr hMl) (by positivity) hR
  · rw [change_scale _ _ _ hv hM,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hc1 (by positivity)
  · rw [Real.mul_rpow hc.le (by positivity : 0 ≤ M^(z.re/α)),← Real.rpow_mul hM.le,div_mul_cancel₀ _ ha0.ne',
      change_scale _ _ _ hv hM,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hc2 (by positivity)
  · rw [show M/l = 1/l*M by ring,show 11 * (1/l*M) = 11/l*M by ring]
    linarith
  · linarith

#print axioms Kimberling.finite_segments
#print axioms Kimberling.strong_blocks

theorem quantitative {α : ℝ} {z : ℂ} (hα : Balance α)
    (hlo : 78788491/100000000 < α) (hhi : α < 78788492/100000000)
    (hw : FiniteWitness canonical z) :
    999997/1000000 < z.re/α ∧ StrongBlocks S α z.re ∧
    ∀ n : ℕ, 1 ≤ n → |da S n| ≤ 44 * (n : ℝ)^α ∧ |db S n| ≤ 20 * (n : ℝ)^α ∧
      |dc S n| ≤ 64 * (n : ℝ)^α := by
  have h1 := hw.1
  have h2 := hw.2.1
  refine ⟨(lt_div_iff₀ hα.1).2 (by linarith),?_,upper_all S hα⟩
  rw [system_unique S canonical]
  exact strong_blocks canonical hα (witness_of_finite _ hw) (by linarith)

#print axioms Kimberling.quantitative
end Kimberling
