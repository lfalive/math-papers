import BVariation

open Real
noncomputable section
namespace Bank

def boost (M : ℝ) := Real.exp (2*M+100)
def limit (M b : ℝ) := ⌈boost M / b⌉₊
def budget (M : ℝ) := 1/2-2/M

variable {M b : ℝ}

lemma boost_pos (M : ℝ) : 0 < boost M := Real.exp_pos _

lemma boost_quad (hM : 100 ≤ M) : M^2 ≤ boost M := by
  have h : 0 ≤ 2*M+100 := by linarith
  unfold boost
  nlinarith [Real.quadratic_le_exp_of_nonneg h]

lemma limit_bounds (M : ℝ) (hb : 0 < b) : 0 < limit M b ∧
    boost M / b ≤ (limit M b:ℝ) ∧ (limit M b:ℝ) < boost M / b + 1 := by
  have h := div_pos (boost_pos M) hb
  exact ⟨Nat.ceil_pos.mpr h,Nat.le_ceil _,Nat.ceil_lt_add_one h.le⟩

lemma budget_bounds (hM : 100 ≤ M) : 0 < budget M ∧ budget M ≤ 1/2 := by
  have hm : 0 < M := by linarith
  unfold budget
  constructor
  · field_simp
    linarith
  · exact sub_le_self _ (by positivity)

lemma budget_cost (hM : 100 ≤ M) :
    2*(1/M) ≤ budget M - M*(1/(2*M+96)) := by
  have hm : 0 < M := by linarith
  unfold budget
  field_simp
  linarith

lemma budget_err (hM : 100 ≤ M) (hb : 0 < b) :
    budget M / limit M b ≤ b / (2*M^2) := by
  have hm : 0 < M := by linarith
  have hk : (0:ℝ) < limit M b := by exact_mod_cast (limit_bounds M hb).1
  have hb' := (div_le_iff₀ hb).mp (limit_bounds M hb).2.1
  rw [div_le_div_iff₀ hk (by positivity)]
  linarith only [hb',boost_quad hM,mul_le_mul_of_nonneg_right
    (budget_bounds hM).2 (sq_nonneg M)]

lemma cost_scale (hM : 100 ≤ M) (hb : 0 < b) :
    M*(1/((2*M)^2 * (b/M / boost M))) ≤ (limit M b:ℝ)/2 := by
  have hm : 0 < M := by linarith
  have he := boost_pos M
  have hb' := (div_le_iff₀ hb).mp (limit_bounds M hb).2.1
  field_simp
  linarith

end Bank
