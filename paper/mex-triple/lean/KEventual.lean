import KBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Kimberling

open Filter Topology
noncomputable section

theorem balance_exists : ∃ α, Balance α := by
  let H := fun x : ℝ => 1 / (2 : ℝ)^x + 1 / (3 : ℝ)^x
  have hc : Continuous H := by
    unfold H
    have h2 : Continuous (fun t : ℝ => (2 : ℝ)^t) := Real.continuous_const_rpow (by norm_num)
    have h3 : Continuous (fun t : ℝ => (3 : ℝ)^t) := Real.continuous_const_rpow (by norm_num)
    exact (continuous_const.div h2 (fun t => (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) t).ne')).add
      (continuous_const.div h3 (fun t => (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) t).ne'))
  have h0 : H 1 < 1 := by norm_num [H]
  have h1 : 1 < H 0 := by norm_num [H]
  obtain ⟨α,hα,eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hc.continuousOn (show (1 : ℝ) ∈ Set.Icc (H 1) (H 0) from ⟨h0.le,h1.le⟩)
  refine ⟨α,lt_of_le_of_ne hα.1 ?_,lt_of_le_of_ne hα.2 ?_,eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

theorem power_div_zero {s : ℝ} (hs : s < 1) :
    Tendsto (fun M : ℝ => M^s/M) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [neg_sub,Real.rpow_sub_one hM.ne']

theorem change_scale (v M s : ℝ) (hv : 0 < v) (hM : 0 < M) :
    (v*M/960000)^s = (v/960000)^s * M^s := by
  rw [← Real.mul_rpow (by positivity) hM.le]
  congr 1
  ring

theorem slack_limit {v α s : ℝ} (hv : 0 < v) (ha : α < 1) (hs : s < 1) :
    Tendsto (fun M : ℝ => slack α (v*M) ((v*M/960000)^s) / M) atTop (𝓝 0) := by
  have h1 := (power_div_zero ha).const_mul (13*v^α)
  have h2 := tendsto_inv_atTop_zero.const_mul (22 : ℝ)
  have h3 := (power_div_zero hs).const_mul ((v/960000)^s)
  have h := (h1.add h2).add h3
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  dsimp [slack]
  rw [Real.mul_rpow hv.le hM.le, change_scale _ _ _ hv hM]
  ring

variable (S : System)

def LongBlocks (s : ℝ) : Prop :=
  ∀ l : ℝ, 9 < l → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ M : ℝ in atTop,
      Run (Above S) (M/l) M (c*M^s) ∧ Run (Below S) (M/l) M (c*M^s)

theorem long_blocks {z : ℂ} (h : Witness S z) (hz : z.re < 1) :
    LongBlocks S z.re := by
  obtain ⟨α,hα⟩ := balance_exists
  intro l hl
  have hl0 : 0 < l := by linarith
  obtain ⟨v,h1,h2⟩ := exists_between (show (33/2 : ℝ) / l < 11/6 by
    rw [div_lt_iff₀ hl0]; linarith)
  have hv : 0 < v := lt_trans (by positivity) h1
  have ha : 0 < 2*v/3 - 11/l := by
    rw [sub_pos,div_lt_iff₀ hl0]
    rw [div_lt_iff₀ hl0] at h1
    linarith
  have hb : 0 < 11 - 6*v := by linarith
  have he := slack_limit hv hα.2.1 hz
  have h0 : 0 < z.re := h.1
  have ht : Tendsto (fun M : ℝ => v*M) atTop atTop :=
    tendsto_id.const_mul_atTop hv
  have hr : Tendsto (fun M : ℝ => (v*M/960000)^z.re) atTop atTop :=
    (tendsto_rpow_atTop h0).comp (ht.atTop_div_const (by norm_num : (0 : ℝ) < 960000))
  refine ⟨(v/960000)^z.re/108,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),ht.eventually (eventually_ge_atTop 2880000),
    hr.eventually (eventually_ge_atTop 31),he.eventually (gt_mem_nhds ha),
    he.eventually (gt_mem_nhds hb)] with M hM hY hR hlo hhi
  rw [div_lt_iff₀ hM] at hlo hhi
  rw [div_mul_eq_mul_div,← change_scale _ _ _ hv hM]
  apply finite_blocks S hα h hY (by positivity) hR
  · rw [show M/l = 1/l*M by ring]
    rw [show 11 * (1/l*M) = 11/l*M by ring]
    linarith
  · linarith

#print axioms Kimberling.balance_exists
#print axioms Kimberling.long_blocks

end
end Kimberling
