import ProfilePrice
import JTransfer

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ShiftBatch
open ShortProfile

def lengthD (n : ℕ) := n / 100 + 1

theorem make_cheap {n : ℕ} (hn : 0 < n) (hy : 1000 ≤ Y n)
    (hb : ((bad n).card:ℝ) ≤ 2.5*Y n)
    (hw : ∀ t, n*((sectionAt (bad n) (lengthD n) t).card:ℝ) ≤ lengthD n*(2.5*Y n)) :
    Cheap n := by
  have hh : (n:ℝ) ≤ 100*(lengthD n:ℝ) := by
    exact_mod_cast (show n ≤ 100*lengthD n by unfold lengthD;omega)
  refine ⟨range (lengthD n),⟨?_,?_⟩,?_⟩
  · intro a ha
    have h := mem_range.mp ha
    unfold lengthD at h
    omega
  · rw [card_range]
    linarith only [hh,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) (lengthD n))]
  rw [card_range]
  apply le_trans (overlap_cost _ _ (Nat.cast_pos.mpr hn) hb hw)
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem ample : ∀ᶠ n : ℕ in atTop, 1000 ≤ Y n := by
  have hl := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).pow (show (0:ℕ) < 2 by decide)
  have hr := hl.bound (show (0:ℝ) < 2*twins/1000 by have := twins_pos;positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hr,
    eventually_ge_atTop 2] with n h hn
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have hu : ((n:ℝ)^(1/2:ℝ))^2 = n := by
    rw [← Real.rpow_mul_natCast h₀.le]
    norm_num
  change ‖(log n)^2‖ ≤ _ * ‖((n:ℝ)^(1/2:ℝ))^2‖ at h
  simp only [Real.norm_eq_abs,hu,abs_of_nonneg (sq_nonneg (log n)),abs_of_pos h₀] at h
  apply le_trans _ (weight n)
  rw [le_div_iff₀ (pow_pos (Real.log_pos hp) _)]
  linarith only [h]

theorem make_good : ∀ᶠ n : ℕ in atTop,
    ((bad n).card:ℝ) ≤ 2.5*Y n →
    (∀ t, n*((sectionAt (bad n) (lengthD n) t).card:ℝ) ≤ lengthD n*(2.5*Y n)) →
    0.333*Y n ≤ (C n).card → good n := by
  filter_upwards [ample,eventually_ge_atTop 1] with n hy hn hb hw hc
  refine ⟨make_cheap hn hy hb hw,?_⟩
  linarith only [hc]

#print axioms make_cheap
#print axioms ample
#print axioms make_good
end ShiftBatch
