import KNear

namespace Kimberling
open Filter Topology
noncomputable section

variable (S : System)

def scaled (α t : ℝ) := Real.exp (-α*t) * profile S t

theorem scaled_bound {α : ℝ} (hα : Balance α) (t : ℝ) (ht : 0 ≤ t) :
    |scaled S α t| ≤ 13 := by
  have ht' := Real.one_le_exp_iff.mpr ht
  have h := upper S hα ⌊Real.exp t⌋₊ (Nat.le_floor (by simpa using ht'))
  have he := Real.rpow_le_rpow (by positivity) (Nat.floor_le (Real.exp_pos t).le) hα.1.le
  rw [Real.rpow_def_of_pos (Real.exp_pos t),Real.log_exp,mul_comm] at he
  have hb : |profile S t| ≤ 13 * Real.exp (α*t) := by unfold profile;linarith
  rw [scaled,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one]

theorem scaled_shift (α t d : ℝ) :
    Real.exp (-α*d) * scaled S α (t-d) = Real.exp (-α*t) * profile S (t-d) := by
  rw [scaled,← mul_assoc,← Real.exp_add,show -α*d+-α*(t-d)=-α*t by ring]

theorem scaled_blend {α : ℝ} (hα : Balance α) :
    Blend (scaled S α) (Real.log 2) (Real.log 3)
      (Real.exp (-α * Real.log 2)) (Real.exp (-α * Real.log 3)) := by
  refine ⟨Real.exp_pos _,Real.exp_pos _,?_,?_⟩
  · have m := hα.2.2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<3)] at m
    simpa only [one_div,neg_mul,Real.exp_neg,mul_comm] using m
  have he : Tendsto (fun t : ℝ => Real.exp (-α*t) * 9) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hα.1)
    simpa only [Function.comp_def,id_eq,neg_mul,zero_mul] using h.mul_const (9 : ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), (Metric.tendsto_nhds.mp he _ hε)] with t ht hm
  rw [Real.dist_eq,sub_zero] at hm ⊢
  rw [scaled_shift,scaled_shift,scaled,← mul_add,← mul_add,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (profile_delay S t ht) (Real.exp_pos _).le)
    (lt_of_le_of_lt (le_abs_self _) hm)

theorem scaled_limsup {α : ℝ} (hα : Balance α) :
    ∃ L : ℝ, 0 ≤ L ∧ Ceiling (scaled S α) L ∧ ∃ x, Peak (scaled S α) L x := by
  let u := fun t => |scaled S α t|
  have hu := isBoundedUnder_of_eventually_le (u := u)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => scaled_bound S hα t ht)
  have hl := isBoundedUnder_of_eventually_ge (f := (atTop : Filter ℝ)) (u := u)
    (Eventually.of_forall fun t => abs_nonneg _)
  obtain ⟨x,hx,hx'⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hu
  refine ⟨limsup u atTop,?_,?_,x,hx',hx⟩
  · exact ge_of_tendsto' hx fun i => abs_nonneg _
  · intro d hd
    exact eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hd) hu

#print axioms Kimberling.scaled_blend
#print axioms Kimberling.scaled_limsup

end
end Kimberling
