import KDecay

namespace Kimberling
open Filter Topology

variable (S : System) {α : ℝ}

theorem scaled_modulus (hα : Balance α) (x d : ℝ) (hd : 0 < d) :
    |scaled S α x - Real.exp (-α*d) * scaled S α (x-d)| ≤
      56 * (1 - Real.exp (-d) + Real.exp (-x))^α := by
  have hx : Real.exp (x-d) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  have hm := Nat.floor_mono hx
  have hu : |profile S x - profile S (x-d)| ≤
      56 * (Real.exp x - Real.exp (x-d) + 1)^α := by
    unfold profile
    rcases hm.eq_or_lt with e|h
    · rw [e,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
    have h1 := Nat.floor_le (Real.exp_pos x).le
    have h2 := Nat.lt_floor_add_one (Real.exp (x-d))
    have h3 := Nat.cast_le (α := ℝ) |>.mpr h.le
    refine (holder S hα _ _ h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow (by linarith) (by linarith) hα.1.le
  rw [scaled_shift,scaled,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq ?_
  have e : Real.exp (-α*x) = Real.exp (-x) ^ α := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1; ring
  rw [mul_left_comm,e,← Real.mul_rpow (Real.exp_pos _).le (by linarith)]
  rw [mul_add,mul_sub,← Real.exp_add,← Real.exp_add,neg_add_cancel,
    show -x+(x-d)=-d by ring,Real.exp_zero,mul_one]

private theorem compare {u v w : ℝ} (hw : 0 ≤ w) :
    |u| ≤ |u-w*v| + w*|u+v| := by
  calc
    _ ≤ |(1+w)*u| := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1+w)]
      nlinarith [abs_nonneg u]
    _ = |u-w*v + w*(u+v)| := by congr 1;ring
    _ ≤ |u-w*v| + |w*(u+v)| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_of_nonneg hw]

theorem amplitude_limit (hα : Balance α) {L d : ℝ} {y : ℕ → ℝ}
    (hd : 0 < d) (hy : Peak (scaled S α) L y)
    (he : Tendsto (fun i => scaled S α (y i) + scaled S α (y i-d)) atTop (𝓝 0)) :
    L ≤ 56 * (1 - Real.exp (-d))^α := by
  have ha := hα.1
  have ht : Tendsto (fun i => 56 * (1 - Real.exp (-d) + Real.exp (-y i))^α +
      Real.exp (-α*d)*|scaled S α (y i)+scaled S α (y i-d)|) atTop
      (𝓝 (56 * (1 - Real.exp (-d))^α)) := by
    have u := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hy.1).const_add (1-Real.exp (-d))
    have v := (u.rpow_const (p := α) (Or.inr ha.le)).const_mul 56
    have w := he.abs.const_mul (Real.exp (-α*d))
    simpa only [Function.comp_def,abs_zero,mul_zero,add_zero] using v.add w
  refine le_of_tendsto_of_tendsto' hy.2 ht ?_
  intro i
  exact (compare (Real.exp_pos (-α*d)).le).trans (add_le_add_left
    (scaled_modulus S hα (y i) d hd) _)

theorem small_limsup (hα : Balance α) {L : ℝ} (hc : Ceiling (scaled S α) L)
    {x : ℕ → ℝ} (hx : Peak (scaled S α) L x) : L ≤ 0 := by
  by_contra! hp
  have ha := hα.1
  have hu : Tendsto (fun d : ℝ => 56 * (1 - Real.exp (-d))^α) (𝓝 0) (𝓝 0) := by
    have u : Continuous (fun d : ℝ => 1 - Real.exp (-d)) := by fun_prop
    have v := ((u.tendsto 0).rpow_const (p := α) (Or.inr ha.le)).const_mul 56
    simpa [Real.zero_rpow ha.ne'] using v
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hu.eventually (gt_mem_nhds hp))
  obtain ⟨d,hd,hδ',y,hy,he⟩ := small_antishift hc (scaled_blend S hα) hx log_irr hδ
  have h1 := h (y := d) (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hd] using hδ')
  exact (not_lt_of_ge (amplitude_limit S hα hd hy he)) h1

theorem scaled_zero (hα : Balance α) :
    Tendsto (scaled S α) atTop (𝓝 0) := by
  obtain ⟨L,_,hc,x,hx⟩ := scaled_limsup S hα
  have h := small_limsup S hα hc hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc ε hε] with t ht
  rw [Real.dist_eq,sub_zero]
  linarith

#print axioms Kimberling.amplitude_limit
#print axioms Kimberling.scaled_zero

end Kimberling
