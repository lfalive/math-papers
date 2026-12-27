import BAdjacent

open MeasureTheory Real Finset
noncomputable section
namespace Bank

abbrev Series := (n : ℕ) → Point n → ℝ

def coef (l : ℝ) (j : ℕ) : ℝ := l^j / j.factorial

def mass (l : ℝ) (k : ℕ) (F : Series) : ℝ :=
  ∑ j ∈ range (k+1), coef l j * energy (F j)

def defect (l : ℝ) (k : ℕ) (F : Series) : ℝ :=
  l * ∑ j ∈ range (k+1), coef l j * energy (F j + T (F (j+1)))

variable {l τ : ℝ} {j k : ℕ} {F : Series}

lemma coef_step (l : ℝ) (j : ℕ) : l * coef l j = (j+1:ℝ) * coef l (j+1) := by
  rw [coef,coef,Nat.factorial_succ,pow_succ]
  push_cast
  have : (j:ℝ)+1 ≠ 0 := by positivity
  field_simp

lemma coef_nonneg (hl : 0 ≤ l) (j : ℕ) : 0 ≤ coef l j := by
  unfold coef
  positivity

lemma energy_nonneg (g : Point j → ℝ) : 0 ≤ energy g :=
  integral_nonneg fun _ => sq_nonneg _

lemma shift_mass (hl : 0 ≤ l) (he : F (k+1) = 0) :
    (∑ j ∈ range (k+1), coef l (j+1)*energy (F (j+1))) ≤ mass l k F := by
  let w (i : ℕ) := coef l i * energy (F i)
  have h₀ : 0 ≤ w 0 := mul_nonneg (coef_nonneg hl 0) (energy_nonneg _)
  have h₁ : w (k+1) = 0 := by simp [w,he,energy]
  have hs := sum_range_succ' w (k+1)
  rw [sum_range_succ w (k+1),h₁] at hs
  change ∑ j ∈ range (k+1), w (j+1) ≤ ∑ j ∈ range (k+1), w j
  linarith

theorem weighted (hl : 0 ≤ l) (ht : 0 ≤ τ) (hF : ∀ j, Profile τ (F j))
    (he : F (k+1) = 0) (r : ℝ) (hr : r ≤ 1) :
    l*r*(1-r)*mass l k F ≤ r*defect l k F +
      (1-r)*τ*(Real.log ((k:ℝ)+1)+1)*mass l k F := by
  let B := (1-r)*τ*(Real.log ((k:ℝ)+1)+1)
  have hB : 0 ≤ B := by
    have hl' := Real.log_nonneg (show (1:ℝ) ≤ k+1 by simp)
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) ht) (by linarith)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (shift_mass hl he) hB))
  unfold mass defect
  rw [← mul_assoc r l,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun j hj => ?_)
  have h := mul_le_mul_of_nonneg_left (adjacent (hF j) (hF (j+1)) r hr)
    (mul_nonneg hl (coef_nonneg hl j))
  have hs := mul_le_mul_of_nonneg_left (cost_bound (show j ≤ k from Nat.le_of_lt_succ (mem_range.mp hj)))
    (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) ht) (coef_nonneg hl (j+1)))
      (energy_nonneg (F (j+1))))
  refine le_trans (le_trans (le_of_eq ?_) h) ?_
  · ring
  · rw [mul_add]
    have hh : l * coef l j * ((1-r)*(cost j*(τ*energy (F (j+1))))) =
        ((j:ℝ)+1) * coef l (j+1) * ((1-r)*(cost j*(τ*energy (F (j+1))))) := by
      rw [coef_step]
    linarith only [hs,hh]

end Bank
