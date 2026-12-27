import KGrowth

namespace Kimberling

noncomputable section

variable (S : System)

def da (j : ℕ) : ℝ := (S.a j : ℝ) - 11/3 * j
def db (j : ℕ) : ℝ := (S.b j : ℝ) - 11/6 * j
def dc (j : ℕ) : ℝ := (S.c j : ℝ) - 11/2 * j

theorem count_at (j : ℕ) : count S.b (S.b j) = j + 1 := by
  have h1 := (lt_count (bStrict S) (S.b j) j).2 le_rfl
  have h2 := (count_le (bStrict S) (S.b j) (j+1)).2 ((bStrict S) (by omega))
  omega

theorem bTop (j : ℕ) : S.b j ≤ 3*j+5 := by
  have := (count_le (bStrict S) (S.b j / 2) j).2 (by have := bBound S j;omega)
  have := (count_le (bStrict S) (S.b j / 3) j).2 (by have := bBound S j;omega)
  have := aCount S (S.b j)
  have := count_at S j
  have := cCount S (S.b j)
  have := all_count S (S.b j)
  omega

theorem entry_formula (j : ℕ) : 6 * db S j = 46/3 - F S (S.b j) := by
  rw [db,F_eq,count_at]
  push_cast
  ring

theorem db_bound {α : ℝ} (hα : Balance α) {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    |db S j| ≤ 20 * (n : ℝ)^α := by
  have h0 : 1 ≤ S.b j := by have := bBound S j;omega
  have h := upper S hα _ h0
  have e := entry_formula S j
  have h1 : (S.b j : ℝ) ≤ 8 * n := by
    exact_mod_cast (show S.b j ≤ 8*n by have := bTop S j;omega)
  have h2 := Real.rpow_le_rpow (by positivity) h1 hα.1.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  have h3 : (8 : ℝ)^α ≤ 8 := Real.rpow_le_self_of_one_le (by norm_num) hα.2.1.le
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) α)
  have h5 := Real.one_le_rpow (show (1 : ℝ) ≤ n by exact_mod_cast hn) hα.1.le
  rw [abs_le]
  constructor <;> linarith [le_abs_self (F S (S.b j)),neg_le_abs (F S (S.b j))]

theorem upper_all {α : ℝ} (hα : Balance α) (n : ℕ) (hn : 1 ≤ n) :
    |da S n| ≤ 44 * (n : ℝ)^α ∧ |db S n| ≤ 20 * (n : ℝ)^α ∧
      |dc S n| ≤ 64 * (n : ℝ)^α := by
  have h := abs_le.mp (db_bound S hα hn le_rfl)
  have k := abs_le.mp (db_bound S hα hn (Nat.sub_le n 1))
  have h1 : (S.a n : ℝ) < 2 * S.b n := by exact_mod_cast aBelow S n
  have h2 : (2 : ℝ) * S.b (n-1) ≤ S.a n := by
    have := aLower S (n-1)
    rw [Nat.sub_add_cancel hn] at this
    exact_mod_cast this
  have h3 := Real.one_le_rpow (show (1 : ℝ) ≤ n by exact_mod_cast hn) hα.1.le
  rw [db] at h k
  rw [Nat.cast_sub hn,Nat.cast_one] at k
  refine ⟨?_,abs_le.mpr h,?_⟩
  · rw [da,abs_le]
    constructor <;> linarith
  · rw [dc,cEq,Nat.cast_add,abs_le]
    constructor <;> linarith

def Above (j : ℕ) (R : ℝ) : Prop := R ≤ da S j ∧ R ≤ db S j ∧ R ≤ dc S j
def Below (j : ℕ) (R : ℝ) : Prop := da S j ≤ -R ∧ db S j ≤ -R ∧ dc S j ≤ -R

theorem below_of_pos {m : ℕ} {R : ℝ} (hr : 31 ≤ R) (hf : R ≤ F S m) :
    ∃ j, count S.b m = j + 1 ∧ Below S j (R/12) := by
  have hp : 0 < count S.b m := by
    by_contra! h
    have e : count S.b m = 0 := by omega
    rw [F_eq,e,Nat.cast_zero] at hf
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h1 : (S.b j : ℝ) ≤ m := by
    exact_mod_cast (lt_count (bStrict S) m j).1 (by omega)
  have h2 : (S.a j : ℝ) < 2 * S.b j := by exact_mod_cast aBelow S j
  have h3 : (S.c j : ℝ) < 3 * S.b j := by exact_mod_cast cUpper S j
  rw [F_eq,hj,Nat.cast_succ] at hf
  refine ⟨j,hj,?_⟩
  unfold Below da db dc
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

theorem above_of_neg {m : ℕ} {R : ℝ} (hr : 31 ≤ R) (hf : F S m ≤ -R) :
    Above S (count S.b m + 1) (R/12) := by
  let j := count S.b m
  have h1 : (m : ℝ) < S.b j := by exact_mod_cast firstAfter (bStrict S) m
  have h2 : (S.b j : ℝ) + 1 ≤ S.b (j+1) := by
    exact_mod_cast (show S.b j + 1 ≤ S.b (j+1) from bStrict S (show j < j+1 by omega))
  have h3 : (2 : ℝ) * S.b j ≤ S.a (j+1) := by exact_mod_cast aLower S j
  have h4 : (3 : ℝ) * S.b j < S.c (j+1) := by exact_mod_cast cLower S j
  rw [F_eq] at hf
  change 11 * (j : ℝ) - 6 * m + 13/3 ≤ -R at hf
  change Above S (j+1) _
  unfold Above da db dc
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms Kimberling.upper_all
#print axioms Kimberling.below_of_pos
#print axioms Kimberling.above_of_neg

end
end Kimberling
