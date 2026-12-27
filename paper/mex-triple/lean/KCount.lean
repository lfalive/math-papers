import KGreedy
import Mathlib.Data.Nat.Find

namespace Kimberling

variable (S : System)

theorem ab (i j : ℕ) : S.a i ≠ S.b j := by
  intro eq
  rcases le_or_gt i j with h|h
  · cases j with
    | zero =>
      have hi : i = 0 := by omega
      simp [hi,S.a0,S.b0] at eq
    | succ j =>
      by_cases e : i = j + 1
      · subst i; exact (S.pickB j).1.2.2 eq.symm
      exact (S.pickB j).1.2.1 ⟨i,by omega,Or.inl eq.symm⟩
  · cases i with
    | zero => omega
    | succ i => exact (S.pickA i).1.2 ⟨j,by omega,Or.inr (Or.inl eq)⟩

theorem ac (i j : ℕ) : S.a i ≠ S.c j := by
  intro eq
  rcases le_or_gt i j with h|h
  · rw [cEq] at eq
    have := (aStrict S).monotone h
    have := bBound S j
    omega
  · cases i with
    | zero => omega
    | succ i => exact (S.pickA i).1.2 ⟨j,by omega,Or.inr (Or.inr eq)⟩

theorem aBound (n : ℕ) : n+1 ≤ S.a n := by
  induction n with
  | zero => simp [S.a0]
  | succ n ih => have := aStrict S (show n < n+1 by omega); omega

theorem bc (i j : ℕ) : S.b i ≠ S.c j := by
  intro eq
  rcases le_or_gt i j with h|h
  · rw [cEq] at eq
    have := (bStrict S).monotone h
    have := aBound S j
    omega
  · cases i with
    | zero => omega
    | succ i => exact (S.pickB i).1.2.1 ⟨j,by omega,Or.inr (Or.inr eq)⟩

open scoped Classical

noncomputable def count (u : ℕ → ℕ) (m : ℕ) : ℕ :=
  if h : ∃ i, m < u i then Nat.find h else 0

variable {u : ℕ → ℕ}

theorem lt_count (hu : StrictMono u) (m i : ℕ) : i < count u m ↔ u i ≤ m := by
  have aux (n : ℕ) : n ≤ u n := by
    induction n with
    | zero => omega
    | succ n ih => have := hu (show n < n + 1 by omega); omega
  have h : ∃ j, m < u j := ⟨m+1,lt_of_lt_of_le (by omega) (aux (m+1))⟩
  rw [count,dite_eq_left h]
  constructor
  · intro hi
    exact le_of_not_gt (Nat.find_min h hi)
  · intro hi
    exact hu.lt_iff_lt.mp (hi.trans_lt (Nat.find_spec h))

theorem firstAfter (hu : StrictMono u) (m : ℕ) : m < u (count u m) := by
  exact lt_of_not_ge fun h => (lt_irrefl _ ((lt_count hu m _).2 h))

theorem count_zero (hu : StrictMono u) (h : 0 < u 0) : count u 0 = 0 := by
  have := lt_count hu 0 0
  omega

theorem count_le (hu : StrictMono u) (m i : ℕ) : count u m ≤ i ↔ m < u i :=
  by rw [← not_lt,lt_count hu];omega

theorem count_grow (hu : StrictMono u) (m : ℕ) :
    count u m ≤ count u (m+1) := by
  rw [count_le hu]
  exact lt_trans (by omega) (firstAfter hu (m+1))

theorem count_hit (hu : StrictMono u) (m i : ℕ) (e : m+1 = u i) :
    count u (m+1) = count u m + 1 := by
  have h : count u m = i := by
    apply le_antisymm ((count_le hu _ _).2 (by omega))
    have p := firstAfter hu m
    exact hu.le_iff_le.mp (by omega)
  have f := (lt_count hu (m+1) i).2 (le_of_eq e.symm)
  have g := (count_le hu (m+1) (i+1)).2 (by rw [e]; exact hu (by omega))
  omega

theorem all_count (m : ℕ) : count S.a m + count S.b m + count S.c m = m := by
  induction m with
  | zero =>
    rw [count_zero (aStrict S) (by rw [S.a0];omega),
      count_zero (bStrict S) (by rw [S.b0];omega),count_zero (cStrict S) (by rw [S.c0];omega)]
  | succ m ih =>
    have miss (v : ℕ → ℕ) (hv : StrictMono v) (he : ∀ j, m+1 ≠ v j) :
        count v (m+1) = count v m := by
      apply le_antisymm _ (count_grow hv m)
      rw [count_le hv]
      have := firstAfter hv m
      have := he (count v m)
      omega
    obtain ⟨i,_,hi⟩ := belowB S m (m+1) (by omega) (by have := bBound S m;omega)
    rcases hi with h|h|h
    · have := count_hit (aStrict S) _ _ h
      have := miss _ (bStrict S) fun j => h ▸ ab S i j
      have := miss _ (cStrict S) fun j => h ▸ ac S i j
      omega
    · have := count_hit (bStrict S) _ _ h
      have := miss _ (aStrict S) fun j => h ▸ (ab S j i).symm
      have := miss _ (cStrict S) fun j => h ▸ bc S i j
      omega
    · have := count_hit (cStrict S) _ _ h
      have := miss _ (aStrict S) fun j => h ▸ (ac S j i).symm
      have := miss _ (bStrict S) fun j => h ▸ (bc S j i).symm
      omega

#print axioms Kimberling.all_count
#print axioms Kimberling.lt_count

end Kimberling
