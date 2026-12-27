import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical leakage bounds for two observations with a triangular window. -/
noncomputable section
namespace Kimberling.Triangle
open Finset

def ray (a d : ℝ) (j : ℕ) : ℝ := 1 / (a + j * d)^2

theorem bound {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    ∑ j ∈ range n, ray a d j ≤ 1/a^2 + 1/(d*a) := by
  have tail (m : ℕ) : (∑ j ∈ range m, ray a d (j+1)) +
      1/(d*(a + m*d)) ≤ 1/(d*a) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_assoc]
      refine le_trans (add_le_add_right ?_ _) ih
      unfold ray
      push_cast
      rw [add_mul, one_mul, ← add_assoc]
      generalize hx : a + k * d = x
      have hp : 0 < x := hx ▸ (by positivity : 0 < a + k*d)
      field_simp
      nlinarith
  cases n with
  | zero => rw [sum_range_zero]; positivity
  | succ n =>
    rw [sum_range_succ']
    have h := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(d*(a+n*d)))).trans (tail n)
    rw [add_comm, show ray a d 0 = 1/a^2 by simp [ray]]
    exact add_le_add_right h _

theorem peel (a d : ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), ray a d j =
      1/a^2 + ∑ j ∈ range n, ray (a+d) d j := by
  rw [sum_range_succ', add_comm]
  congr 1
  · simp [ray]
  apply sum_congr rfl
  intro j _
  unfold ray
  push_cast
  ring

theorem gap :
    8 * 1.00001 / 0.00248^2 * (∑' j, ray 2770 2770 j) ≤ 0.29 := by
  have h : (∑' j, ray 2770 2770 j) ≤ 1.70/2770^2 := by
    refine Real.tsum_le_of_sum_range_le (fun n => by unfold ray; positivity) ?_
    rintro (_|_|n)
    · norm_num
    · norm_num [peel, ray]
    rw [peel, peel]
    have u := bound (a:=2770+2770+2770) (d:=2770) (by norm_num) (by norm_num) n
    exact (add_le_add_right (add_le_add_right u _) _).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8 * 1.00001 / 0.00248^2)).trans
    (by norm_num)

theorem mean :
    8 * 1.00001 / 0.00248^2 * (∑' j, ray 1620 2770 j) ≤ 0.68 := by
  have h : (∑' j, ray 1620 2770 j) ≤ 1.36/1620^2 := by
    refine Real.tsum_le_of_sum_range_le (fun n => by unfold ray; positivity) ?_
    rintro (_|n)
    · norm_num
    rw [peel]
    have u := bound (a:=1620+2770) (d:=2770) (by norm_num) (by norm_num) n
    exact (add_le_add_right u _).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8 * 1.00001 / 0.00248^2)).trans
    (by norm_num)

def cost (a : ℝ) := 8 * 1.00001 / 0.00248^2 * (∑' j, ray a 2770 j)

theorem signs {M E P N : ℝ} (h : 0 ≤ M) (err : E ≤ 0.005*M)
    (obs : M - cost 2770 * M - E ≤ P + N) (avg : |P - N| ≤ cost 1620 * M + E) :
    0.01 * M ≤ P ∧ 0.01 * M ≤ N := by
  have g := mul_le_mul_of_nonneg_right (show cost 2770 ≤ 0.29 from gap) h
  have b := mul_le_mul_of_nonneg_right (show cost 1620 ≤ 0.68 from mean) h
  obtain ⟨hn, hp⟩ := abs_le.mp avg
  constructor <;> linarith

#print axioms bound
#print axioms peel
#print axioms gap
#print axioms mean
#print axioms signs
end Kimberling.Triangle
