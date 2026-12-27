import BWindow

open MeasureTheory Real Set
noncomputable section
namespace Bank

variable {z u : ℝ}

lemma density_supp (hz : 0 < z) (hu : 0 < u) (t : ℝ) (ht : density z u t ≠ 0) :
    z < t ∧ t < u := by
  apply base_supp hz hu
  exact fun h => ht (by simp [density,h])

lemma density_interval (hz : 0 < z) (hu : 0 < u) (hw : z ≤ u) (f : ℝ → ℝ)
    (hf : ∀ t, density z u t = 0 → f t = 0) : (∫ t, f t) = ∫ t in z..u, f t := by
  rw [intervalIntegral.integral_of_le hw]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  apply hf
  by_contra h
  have he := density_supp hz hu t h
  exact ht ⟨he.1,he.2.le⟩

lemma avg_bound (hz : 0 < z) (hu : 0 < u) (hw : z ≤ u) (ha : 0 < area z u) :
    mean (density z u) ≤ u / area z u := by
  have h := mark_density hz hu ha
  have hc : Continuous (fun t => t * density z u t) := continuous_id.mul h.cont
  unfold mean
  rw [density_interval hz hu hw _ (fun t ht => by simp [ht])]
  apply le_trans (intervalIntegral.integral_mono_on hw (hc.intervalIntegrable z u)
    (intervalIntegrable_const (c:=1/area z u)) (fun t ht => density_bound hz ha ht.1))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ hz.le) ha.le

lemma moment_bound (hz : 0 < z) (hu : 0 < u) (ha : 0 < area z u) :
    moment (density z u) ≤ 1 / area z u := by
  have h := mark_density hz hu ha
  have he : 1/area z u = (1/area z u)*(∫ t, density z u t) := by rw [h.one,mul_one]
  rw [he,← integral_const_mul]
  apply integral_mono h.mom_int (h.int.const_mul _)
  intro t
  by_cases ht : density z u t = 0
  · simp [ht]
  change t * density z u t ^ 2 ≤ _ * _
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (density_bound hz ha (density_supp hz hu _ ht).1.le) (h.nn t)

lemma square_inv (hz : 0 < z) (hw : z ≤ u) :
    (∫ t in z..u, (t⁻¹)^2) ≤ z⁻¹ := by
  have hu := hz.trans_le hw
  have ht : (0:ℝ) ∉ uIcc z u := by rw [uIcc_of_le hw]; exact fun h => hz.not_ge h.1
  have hi := integral_zpow (n:=(-2:ℤ)) (.inr ⟨by decide,ht⟩)
  norm_num [zpow_neg,inv_pow] at hi ⊢
  linarith [inv_pos.mpr hu]

lemma sq_bound (hz : 0 < z) (hu : 0 < u) (hw : z ≤ u) (ha : 0 < area z u) :
    normSq (density z u) ≤ 1 / (area z u ^ 2 * z) := by
  have h := mark_density hz hu ha
  have hc : ContinuousOn (fun t : ℝ => (t⁻¹)^2) (uIcc z u) := by
    rw [uIcc_of_le hw]
    exact ((continuousOn_id (s:=Icc z u)).inv₀ (fun t ht => (hz.trans_le ht.1).ne')).pow 2
  unfold normSq
  rw [density_interval hz hu hw _ (fun t ht => by simp [ht])]
  apply le_trans (b:=∫ t in z..u, (1/area z u)^2 * (t⁻¹)^2)
  · refine intervalIntegral.integral_mono_on hw ((h.cont.pow 2).intervalIntegrable _ _)
      (hc.intervalIntegrable.const_mul _) ?_
    intro t ht
    rw [← mul_pow]
    apply pow_le_pow_left₀ (h.nn t)
    rw [← div_eq_mul_inv,le_div_iff₀ (hz.trans_le ht.1),mul_comm]
    exact density_bound hz ha ht.1
  · rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (square_inv hz hw) (sq_nonneg _)).trans_eq ?_
    field_simp

end Bank
