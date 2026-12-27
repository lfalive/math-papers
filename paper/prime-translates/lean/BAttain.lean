import BScale
import BBounds
import BRank

open Real
noncomputable section
namespace Bank

variable {M b l : ℝ}

def chosen (M b : ℝ) := density (b/M / boost M) (b/M)

lemma parameters (hM : 100 ≤ M) (hb : 0 < b) :
    Mark (chosen M b) ∧ mean (chosen M b) ≤ b/(2*M^2) ∧
    moment (chosen M b) ≤ 1/(2*M+96) ∧ M * normSq (chosen M b) ≤ (limit M b:ℝ)/2 := by
  have hm : 0 < M := by linarith
  have he := boost_pos M
  let u := b/M
  let z := u/boost M
  have hu : 0 < u := div_pos hb hm
  have hz : 0 < z := div_pos hu he
  have hw : 4*z ≤ u := by
    have : 4 ≤ boost M := by linarith [Real.add_one_le_exp (2*M+100),show boost M = Real.exp (2*M+100) from rfl]
    unfold z
    rw [← mul_div_assoc,div_le_iff₀ he]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left this hu.le)
  have hs : 2*M+96 ≤ area z u := by
    refine le_trans ?_ (normalizer hz hu hw)
    rw [show (u/2)/(2*z) = boost M/4 by unfold z; field_simp; norm_num,
      Real.log_div he.ne' (by norm_num),boost,Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have ha : 0 < area z u := by linarith
  have hw' : z ≤ u := by linarith
  unfold chosen
  refine ⟨mark_density hz hu ha,(avg_bound hz hu hw' ha).trans ?_,
    (moment_bound hz hu ha).trans ?_,?_⟩
  · refine (div_le_div_of_nonneg_left hu.le (by positivity : 0 < 2*M)
        (show 2*M ≤ area z u by linarith)).trans_eq ?_
    unfold u
    field_simp
  · exact div_le_div_of_nonneg_left zero_le_one (by positivity) hs
  · refine le_trans ?_ (cost_scale hM hb)
    apply mul_le_mul_of_nonneg_left _ hm.le
    refine (sq_bound hz hu hw' ha).trans ?_
    exact div_le_div_of_nonneg_left zero_le_one (by change 0 < (2*M)^2 * z; positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (show 2*M ≤ area z u by linarith) 2) hz.le)

lemma trial_comparison (hM : 100 ≤ M) (hb : 0 < b) (hl : 0 ≤ l) (hl' : l ≤ M) :
    let F := trial (chosen M b) (budget M) (limit M b)
    0 < mass l (limit M b) F ∧ defect l (limit M b) F ≤ b^2/M * mass l (limit M b) F := by
  obtain ⟨h,hu,hmom,hcost⟩ := parameters hM hb
  have hm : 0 < M := by linarith
  have ht := (budget_bounds hM).1
  have hk := (limit_bounds M hb).1
  refine comparison h hk ht.le hl (d:=1/M) (by positivity) (by positivity) ?_ ?_ ?_
  · exact (mul_le_mul_of_nonneg_right hl' (normSq_nn _)).trans hcost
  · exact (budget_cost hM).trans (sub_le_sub_left (mul_le_mul hl' hmom h.moment_nn hm.le) _)
  · have hs : mean (chosen M b) + budget M / limit M b ≤ b / M^2 := by
      linarith only [hu,budget_err hM hb,show b/(2*M^2)+b/(2*M^2)=b/M^2 by ring]
    have hp := add_nonneg h.mean_nn (div_nonneg ht.le (Nat.cast_nonneg (limit M b)))
    exact (mul_le_mul hl' (pow_le_pow_left₀ hp hs 2) (sq_nonneg _) hm.le).trans_eq (by field_simp)

/-- No hypothesis on the existence of a profile. The same k and family work for 0 ≤ l ≤ M. -/
theorem attainable (hM : 100 ≤ M) (hb : 0 < b) :
    ∃ (k : ℕ) (F : Series), (k:ℝ) < Real.exp (2*M+100) / b + 1 ∧
      (∀ j, Profile (1/2-2/M) (F j)) ∧ F (k+1) = 0 ∧
      ∀ l : ℝ, 0 ≤ l → l ≤ M →
        0 < mass l k F ∧ defect l k F ≤ b^2/M * mass l k F := by
  have hk := limit_bounds M hb
  exact ⟨limit M b,trial (chosen M b) (budget M) (limit M b),hk.2.2,
    trial_profile (parameters hM hb).1 _ _,trial_end _ _ hk.1,
    fun _ hl hl' => trial_comparison hM hb hl hl'⟩

/-- The same exponential scale is necessary even with the full half-simplex. -/
theorem necessary {k : ℕ} {F : Series} {τ : ℝ} (hM : 100 ≤ M) (hb : 0 < b) (hb' : b ≤ M)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (hp : ∀ j, Profile τ (F j)) (hend : F (k+1) = 0)
    (hw : 0 < mass M k F) (hv : defect M k F ≤ b^2/M * mass M k F) :
    Real.exp (2*M - 4*b - 1) ≤ k+1 := by
  have hm : 0 < M := by linarith
  have he : b^2/M ≤ M := (div_le_iff₀ hm).mpr (by nlinarith)
  have hr := rank_bound (by positivity) he ht hp hend hw hv
  have hs : Real.sqrt M * Real.sqrt (b^2/M) = b := by
    rw [← Real.sqrt_mul hm.le,mul_div_cancel₀ _ hm.ne',Real.sqrt_sq hb.le]
  have hl := Real.log_nonneg (show 1 ≤ (k:ℝ)+1 by simp)
  have hh := mul_le_mul_of_nonneg_right ht' (show 0 ≤ Real.log ((k:ℝ)+1)+1 by linarith)
  rw [← Real.le_log_iff_exp_le (by positivity : 0 < (k:ℝ)+1)]
  linarith only [hr,hh,hs,Real.sq_sqrt hm.le,sq_nonneg (Real.sqrt (b^2/M))]

end Bank
