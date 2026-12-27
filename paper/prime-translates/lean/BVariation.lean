import BMass

open MeasureTheory Real Finset
noncomputable section
namespace Bank

variable {g : ℝ → ℝ} {k : ℕ} {l d τ : ℝ}

lemma big_mass (hl : 0 ≤ l) (h : Mark g) (hk : 0 < k) (hd : 0 ≤ d)
    (hcost : l * normSq g ≤ k / 2) (hroom : 2*d ≤ τ - l * moment g) :
    d^2 * total g l k ≤ mass l k (trial g τ k) := by
  have ht := total_pos hl g k
  have hr : total g l k ≤ 2 * retained g l k := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
    linarith only [loss hl g hk,mul_le_mul_of_nonneg_right hcost ht.le]
  have hs : d^2*total g l k ≤
      2*d*τ * retained g l k - d^2*total g l k -
      2*d * (∑ j ∈ range (k+1), coef l j * decay k j * load g j) := by
    have hret : 0 ≤ retained g l k := by linarith
    linarith only [mul_le_mul_of_nonneg_left (used_load hl h hk) hd,
      mul_le_mul_of_nonneg_right hroom (mul_nonneg hd hret),
      mul_le_mul_of_nonneg_left hr (sq_nonneg d)]
  apply hs.trans
  unfold retained total mass
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (energy_lower h hd k j τ) (coef_nonneg hl j))

lemma small_defect (hl : 0 ≤ l) (h : Mark g) (hk : 0 < k) (ht : 0 ≤ τ) :
    defect l k (trial g τ k) ≤ l * (mean g + τ / k)^2 * total g l k := by
  unfold defect total
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  exact le_trans (mul_le_mul_of_nonneg_left (trial_error h ht hk j) (coef_nonneg hl j))
    (le_of_eq (by ring))

/-- A single finite product family works for every intensity in the allowed range. -/
theorem comparison (h : Mark g) (hk : 0 < k) (ht : 0 ≤ τ)
    (hl : 0 ≤ l) (hd : 0 < d) {η : ℝ} (he : 0 ≤ η)
    (hcost : l * normSq g ≤ k / 2) (hroom : 2*d ≤ τ - l * moment g)
    (herr : l * (mean g + τ/k)^2 ≤ η*d^2) :
    0 < mass l k (trial g τ k) ∧ defect l k (trial g τ k) ≤ η * mass l k (trial g τ k) := by
  have ha := big_mass hl h hk hd.le hcost hroom
  have hs := total_pos hl g k
  refine ⟨lt_of_lt_of_le (mul_pos (by positivity) hs) ha,(small_defect hl h hk ht).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right herr hs.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ha he

end Bank
