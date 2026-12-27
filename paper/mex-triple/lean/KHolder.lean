import KDeviation

namespace Kimberling
noncomputable section

variable (S : System)

theorem local_count (m n : ℕ) (h : m ≤ n) :
    count S.b m ≤ count S.b n ∧ count S.b n ≤ count S.b m + (n-m) := by
  constructor
  · rw [count_le (bStrict S)]
    exact h.trans_lt (firstAfter (bStrict S) n)
  · rw [count_le (bStrict S)]
    have e (k : ℕ) : m + k < S.b (count S.b m + k) := by
      induction k with
      | zero => simpa using firstAfter (bStrict S) m
      | succ k ih =>
        have := bStrict S (show count S.b m + k < count S.b m + (k+1) by omega)
        omega
    have := e (n-m)
    omega

theorem local_slope (m n : ℕ) (h : m ≤ n) :
    |F S n - F S m| ≤ 6 * ((n : ℝ)-m) := by
  obtain ⟨h1,h2⟩ := local_count S m n h
  have h1' : (count S.b m : ℝ) ≤ count S.b n := by exact_mod_cast h1
  have h2' : (count S.b n : ℝ) ≤ count S.b m + ((n : ℝ)-m) := by
    rw [← Nat.cast_sub h]
    exact_mod_cast h2
  rw [F_eq,F_eq,abs_le]
  have h' : (m : ℝ) ≤ n := by exact_mod_cast h
  constructor <;> linarith

theorem delay_all (n : ℕ) :
    |F S n + F S (n/2) + F S (n/3)| ≤ 13 := by
  by_cases h : 1 ≤ n
  · exact (delay S n h).trans (by norm_num)
  have : n = 0 := by omega
  subst n
  have h0 := count_zero (bStrict S) (by rw [S.b0];omega)
  norm_num [F_eq,h0]

def cost (m n : ℕ) := |F S n - F S m| + 26

theorem subadditive (m n : ℕ) :
    cost S m n ≤ cost S (m/2) (n/2) + cost S (m/3) (n/3) := by
  have hm := abs_le.mp (delay_all S m)
  have hn := abs_le.mp (delay_all S n)
  have h2 := le_abs_self (F S (n/2)-F S (m/2))
  have h3 := le_abs_self (F S (n/3)-F S (m/3))
  have g2 := neg_le_abs (F S (n/2)-F S (m/2))
  have g3 := neg_le_abs (F S (n/3)-F S (m/3))
  unfold cost
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith

theorem shifted_holder {α : ℝ} (hα : Balance α) (m n : ℕ) (h : m+2 ≤ n) :
    cost S m n ≤ 56 * ((n : ℝ) - m - 1)^α := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    have h1 : (1 : ℝ) ≤ n - (m : ℝ) - 1 := by
      have h' : (m : ℝ) + 2 ≤ n := by exact_mod_cast h
      linarith
    by_cases h6 : m + 6 ≤ n
    · have h2 := ih (n/2) (by omega) (m/2) (by omega)
      have h3 := ih (n/3) (by omega) (m/3) (by omega)
      have g2 : (↑(n/2 : ℕ) : ℝ) - ↑(m/2 : ℕ) - 1 ≤ ((n : ℝ) - m - 1)/2 := by
        have e : (↑(n/2 : ℕ) : ℝ) * 2 + m ≤ (↑(m/2 : ℕ) : ℝ) * 2 + n + 1 := by
          exact_mod_cast (show n/2*2+m ≤ m/2*2+n+1 by omega)
        linarith
      have g3 : (↑(n/3 : ℕ) : ℝ) - ↑(m/3 : ℕ) - 1 ≤ ((n : ℝ) - m - 1)/3 := by
        have e : (↑(n/3 : ℕ) : ℝ) * 3 + m ≤ (↑(m/3 : ℕ) : ℝ) * 3 + n + 2 := by
          exact_mod_cast (show n/3*3+m ≤ m/3*3+n+2 by omega)
        linarith
      have b2 : (↑(m/2 : ℕ) : ℝ) + 1 ≤ ↑(n/2 : ℕ) := by
        exact_mod_cast (show m/2+1 ≤ n/2 by omega)
      have b3 : (↑(m/3 : ℕ) : ℝ) + 1 ≤ ↑(n/3 : ℕ) := by
        exact_mod_cast (show m/3+1 ≤ n/3 by omega)
      have a2 := Real.rpow_le_rpow (by linarith) g2 hα.1.le
      have a3 := Real.rpow_le_rpow (by linarith) g3 hα.1.le
      have e := power_split hα (x := (n : ℝ) - m - 1) (by linarith)
      linarith [subadditive S m n]
    have h5 : (n : ℝ) ≤ m + 5 := by exact_mod_cast (show n ≤ m+5 by omega)
    have hp := Real.one_le_rpow h1 hα.1.le
    unfold cost
    linarith [local_slope S m n (by omega)]

theorem holder {α : ℝ} (hα : Balance α) (m n : ℕ) (h : m < n) :
    |F S n - F S m| ≤ 56 * ((n : ℝ) - m)^α := by
  by_cases h2 : m+2 ≤ n
  · have h2' : (m : ℝ) + 2 ≤ n := by exact_mod_cast h2
    have e := shifted_holder S hα m n h2
    unfold cost at e
    have p := Real.rpow_le_rpow (x := (n : ℝ)-m-1) (y := (n : ℝ)-m)
      (by linarith) (by linarith) hα.1.le
    linarith
  have h1 : (n : ℝ) - m = 1 := by
    have h' : (n : ℝ) = m + 1 := by exact_mod_cast (show n = m+1 by omega)
    linarith
  rw [h1,Real.one_rpow]
  linarith [local_slope S m n h.le]

#print axioms Kimberling.shifted_holder
#print axioms Kimberling.holder

end
end Kimberling
