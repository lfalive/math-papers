import Mathlib

open Finset Real
noncomputable section
namespace Pool

/-- A one-step bounded differences estimate.  All possible new potentials are in
    [base-D,base], and their average dominates the current potential. -/
theorem one_draw {S : Finset ℕ} (hs : S.Nonempty) {Y : ℕ → ℝ} {v base D t : ℝ}
    (ht : 0 ≤ t) (hsmall : t*D ≤ 1)
    (hb : ∀ p ∈ S, base-D ≤ Y p ∧ Y p ≤ base)
    (hm : (S.card:ℝ) * v ≤ ∑ p ∈ S, Y p) :
    ∑ p ∈ S, exp (-t * Y p) ≤ S.card * (exp ((t*D)^2) * exp (-t*v)) := by
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  let a := (∑ p ∈ S, Y p)/(S.card:ℝ)
  have ha : S.card * a = ∑ p ∈ S, Y p := mul_div_cancel₀ _ hc.ne'
  have he : v ≤ a := (le_div_iff₀ hc).mpr (by linarith)
  have hl : base-D ≤ a := by
    apply le_of_mul_le_mul_left _ hc
    rw [ha,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun p hp => (hb p hp).1)
  have hu : a ≤ base := by
    apply le_of_mul_le_mul_left _ hc
    rw [ha,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun p hp => (hb p hp).2)
  let z := fun p => t*(a-Y p)
  have hz (p : ℕ) (hp : p ∈ S) : |z p| ≤ t*D := by
    rw [show z p = t*(a-Y p) from rfl,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(hb p hp).2],
      by linarith [(hb p hp).1]⟩) ht
  have hz' : ∑ p ∈ S, z p = 0 := by
    unfold z
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,ha,sub_self,mul_zero]
  have hb' (p : ℕ) (hp : p ∈ S) : exp (z p) ≤ exp ((t*D)^2) + z p := by
    have hi := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hz p hp).trans hsmall))).2
    have hq := pow_le_pow_left₀ (abs_nonneg _) (hz p hp) 2
    rw [sq_abs] at hq
    linarith [Real.add_one_le_exp ((t*D)^2)]
  calc
    _ = ∑ p ∈ S, (exp (z p) * exp (-t*a)) := by
      apply sum_congr rfl
      intro p _
      rw [← exp_add]
      unfold z
      congr 1
      ring
    _ ≤ ∑ p ∈ S, (exp ((t*D)^2) + z p) * exp (-t*a) := by
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hb' p hp) (exp_pos _).le
    _ = S.card * (exp ((t*D)^2) * exp (-t*a)) := by
      rw [← sum_mul,sum_add_distrib,hz',add_zero,sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left he ht]))
        (exp_pos _).le) hc.le

lemma power_lower {U : Finset ℕ} {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    {c : ℝ} (hc : 0 ≤ c) (h : U.card * c ≤ ∑ n ∈ U, b n) (k : ℕ) :
    U.card * c^k ≤ ∑ n ∈ U, b n ^ k := by
  rcases U.eq_empty_or_nonempty with hU|hU
  · simp [hU]
  have hp : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hU
  have hi : 0 < (U.card:ℝ)⁻¹ := inv_pos.mpr hp
  have he := (convexOn_pow (𝕜:=ℝ) k).map_sum_le (t:=U)
    (w:=fun _ => (U.card:ℝ)⁻¹) (p:=b)
    (fun _ _ => hi.le) (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne'])
    (fun n _ => hb n)
  simp only [smul_eq_mul,← mul_sum] at he
  have h₁ : c ≤ (U.card:ℝ)⁻¹ * ∑ n ∈ U, b n := (le_inv_mul_iff₀ hp).mpr h
  exact (le_inv_mul_iff₀ hp).mp ((pow_le_pow_left₀ hc h₁ k).trans he)

end Pool
