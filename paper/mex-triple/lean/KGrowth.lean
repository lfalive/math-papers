import KDelay
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Kimberling

noncomputable section

variable (S : System)

def F (n : ℕ) : ℝ := (threeF S n : ℝ) / 3

theorem F_eq (n : ℕ) : F S n = 11 * (count S.b n : ℝ) - 6 * n + 13/3 := by
  unfold F threeF
  push_cast
  ring

theorem delay (n : ℕ) (hn : 1 ≤ n) :
    |F S n + F S (n/2) + F S (n/3)| ≤ 9 := by
  obtain ⟨h,g⟩ := delayBound S n hn
  have h' : (-27 : ℝ) ≤ (threeF S n : ℝ) + threeF S (n/2) + threeF S (n/3) := by
    exact_mod_cast h
  have g' : (threeF S n : ℝ) + threeF S (n/2) + threeF S (n/3) ≤ 27 := by
    exact_mod_cast g
  unfold F
  rw [abs_le]
  constructor <;> linarith

def Balance (α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 1 / (2 : ℝ)^α + 1 / (3 : ℝ)^α = 1

theorem power_split {α : ℝ} (hα : Balance α) {x : ℝ} (hx : 0 ≤ x) :
    (x/2)^α + (x/3)^α = x^α := by
  rw [Real.div_rpow hx (by norm_num),Real.div_rpow hx (by norm_num)]
  calc
    _ = x^α * (1 / (2 : ℝ)^α + 1 / (3 : ℝ)^α) := by ring
    _ = x^α := by rw [hα.2.2,mul_one]

theorem upper {α : ℝ} (hα : Balance α) (n : ℕ) (hn : 1 ≤ n) :
    |F S n| + 9 ≤ 13 * (n : ℝ)^α := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 3
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hp := Real.one_le_rpow hn' hα.1.le
      have hc : count S.b 1 = 0 := by
        have := (count_le (bStrict S) 1 0).2 (by rw [S.b0];omega)
        omega
      have hd := count_hit (bStrict S) 1 0 S.b0.symm
      rw [F_eq]
      have hh : n = 1 ∨ n = 2 := by omega
      rcases hh with rfl | rfl <;> norm_num [hd,hc,abs_of_neg] at *; linarith
    have h2 := ih (n/2) (by omega) (by omega)
    have h3 := ih (n/3) (by omega) (by omega)
    have g2 : ((n/2 : ℕ) : ℝ) ≤ (n : ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show n/2*2 ≤ n by omega)
    have g3 : ((n/3 : ℕ) : ℝ) ≤ (n : ℝ)/3 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show n/3*3 ≤ n by omega)
    have b2 := Real.rpow_le_rpow (by positivity) g2 hα.1.le
    have b3 := Real.rpow_le_rpow (by positivity) g3 hα.1.le
    have sp := power_split hα (x := (n : ℝ)) (by positivity)
    have hd := abs_le.mp (delay S n hn)
    have hf : |F S n| ≤ 9 + |F S (n/2)| + |F S (n/3)| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (F S (n/2)), le_abs_self (F S (n/3)),
        neg_le_abs (F S (n/2)),neg_le_abs (F S (n/3))]
    linarith

#print axioms Kimberling.upper
#print axioms Kimberling.delay

end
end Kimberling
