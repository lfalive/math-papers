import KHolder

namespace Kimberling
noncomputable section

variable (S : System)

private theorem grows (n r : ℕ) : S.b n + r ≤ S.b (n+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := bStrict S (show n+r < n+(r+1) by omega)
    omega

theorem c_spacing (n r : ℕ) : S.c n + 3*r ≤ S.c (n+r) + 1 := by
  rw [cEq,cEq]
  have := grows S n r
  cases n with
  | zero =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.zero_add,S.a0,S.b0]
      have := aLower S r
      have := bBound S r
      have := bBound S (r+1)
      omega
  | succ n =>
    have h := grows S n r
    have u := aUpper S n
    have l := aLower S (n+r)
    rw [show n+1+r=n+r+1 by omega] at *
    omega

theorem b_spacing (n r : ℕ) : S.b (n+r) ≤ S.b n + 6*r + 2 := by
  let m := S.b n
  let l := m + 6*r + 2
  have eq : count S.a m = count S.b (m/2) + 1 := by
    have := aCount S m
    by_contra h
    obtain ⟨i,hi⟩ := aCollision S m (by dsimp [m];have := bBound S n;omega) (by omega)
    exact bc S n i hi
  have a1 := (aCount S l).2
  have a2 := (local_count S (m/2) (l/2) (by dsimp [l];omega)).2
  have hA : count S.a l ≤ count S.a m + 3*r + 1 := by dsimp [l] at *;omega
  have hC : count S.c l ≤ count S.c m + 2*r + 1 := by
    rw [count_le (cStrict S)]
    have h1 := firstAfter (cStrict S) m
    have h2 := c_spacing S (count S.c m) (2*r+1)
    rw [← Nat.add_assoc] at h2
    dsimp [l]
    omega
  have h1 := all_count S m
  have h2 := all_count S l
  have hB : n+r < count S.b l := by
    have h3 : count S.b m = n+1 := count_at S n
    dsimp [l] at *
    omega
  exact (lt_count (bStrict S) _ _).1 hB

theorem gap_bounds (n : ℕ) :
    S.a (n+1) ≤ S.a n + 17 ∧ S.b (n+1) ≤ S.b n + 8 ∧ S.c (n+1) ≤ S.c n + 23 := by
  have := b_spacing S n 1
  rw [cEq,cEq]
  cases n with
  | zero =>
    have := aUpper S 0
    rw [S.a0,S.b0]
    have := S.b0
    omega
  | succ n =>
    have := aUpper S (n+1)
    have := aLower S n
    have := b_spacing S n 2
    have := b_spacing S n 1
    rw [show n+1+1=n+2 by omega] at *
    omega

#print axioms Kimberling.b_spacing
#print axioms Kimberling.gap_bounds

theorem middle_holder {α : ℝ} (hα : Balance α) (i k : ℕ) (hk : 1 ≤ k) :
    |db S (i+k) - db S i| ≤ 112 * (k : ℝ)^α := by
  have h := bStrict S (show i < i+k by omega)
  have hs := holder S hα _ _ h
  have h' : (S.b i : ℝ) < S.b (i+k) := by exact_mod_cast h
  have d : (S.b (i+k) : ℝ) - S.b i ≤ 12*k := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show S.b (i+k) ≤ 12*k + S.b i by have := b_spacing S i k;omega)
  have h1 := Real.rpow_le_rpow (by linarith) d hα.1.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 12) hα.2.1.le)
    (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) k) α)
  rw [abs_le] at hs ⊢
  constructor <;> linarith [entry_formula S i,entry_formula S (i+k)]

#print axioms Kimberling.middle_holder
end
end Kimberling
