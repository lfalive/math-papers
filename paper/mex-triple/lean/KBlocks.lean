import KDeviation
import KScale

namespace Kimberling

noncomputable section

variable (S : System)

private theorem inc {u : ℕ → ℕ} (h : StrictMono u) (i k : ℕ) :
    (u i : ℝ) + k ≤ u (i+k) := by
  have ha : u i + k ≤ u (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (show i+k < i+(k+1) by omega)
      omega
  exact_mod_cast ha

theorem above_run {j k : ℕ} {R : ℝ} (h : Above S j (R/12)) (hk : (k : ℝ) ≤ R/108) :
    Above S (j+k) (R/108) := by
  have := inc (aStrict S) j k
  have := inc (bStrict S) j k
  have := inc (cStrict S) j k
  unfold Above da db dc at h ⊢
  rw [Nat.cast_add]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem below_run {j k : ℕ} {R : ℝ} (h : Below S (j+k) (R/12)) (hk : (k : ℝ) ≤ R/108) :
    Below S j (R/108) := by
  have := inc (aStrict S) j k
  have := inc (bStrict S) j k
  have := inc (cStrict S) j k
  unfold Below da db dc at h ⊢
  rw [Nat.cast_add] at h
  exact ⟨by linarith,by linarith,by linarith⟩

def Run (P : ℕ → ℝ → Prop) (l r span : ℝ) : Prop :=
  ∃ i : ℕ, l ≤ i ∧ (i : ℝ) + ⌊span⌋₊ ≤ r ∧ ∀ k ≤ ⌊span⌋₊, P (i+k) span

def slack (α Y R : ℝ) : ℝ := 13 * Y^α + 22 + R

theorem location {Y t α : ℝ} (hα : Balance α) (hY : 2880000 ≤ Y) (ht : t ∈ Set.Ioc (Y/9) Y) :
    2*Y/3 - (13*Y^α+22) ≤ 11 * (count S.b ⌊t⌋₊ : ℝ) - 11 ∧
    11 * (count S.b ⌊t⌋₊ : ℝ) + 11 ≤ 6*Y + (13*Y^α+22) := by
  have hm : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num;linarith [ht.1])
  have h1 := Nat.floor_le (by linarith [ht.1] : 0 ≤ t)
  have h2 := Nat.lt_floor_add_one t
  have h3 := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) ⌊t⌋₊) (h1.trans ht.2) hα.1.le
  have hg := upper S hα ⌊t⌋₊ hm
  rw [F_eq] at hg
  have h4 := abs_le.mp (le_of_add_le_of_nonneg_left hg (by norm_num))
  constructor <;> linarith [ht.1,ht.2]

theorem finite_blocks {Y α l r : ℝ} {z : ℂ} (hα : Balance α) (h : Witness S z)
    (hY : 2880000 ≤ Y) (hl : 0 ≤ l)
    (hr : 31 ≤ (Y/960000)^z.re)
    (lo : 11*l + slack α Y ((Y/960000)^z.re) ≤ 2*Y/3)
    (hi : 6*Y + slack α Y ((Y/960000)^z.re) ≤ 11*r) :
    Run (Above S) l r ((Y/960000)^z.re/108) ∧ Run (Below S) l r ((Y/960000)^z.re/108) := by
  let R := (Y/960000)^z.re
  obtain ⟨⟨t,ht,hft⟩,⟨w,hw,hfw⟩⟩ := scale_signs S h hY (by linarith)
  obtain ⟨j,hj,hbelow⟩ := below_of_pos S hr hft
  have habove := above_of_neg S hr hfw
  have h1 := location S hα hY hw
  have h2 := location S hα hY ht
  rw [hj,Nat.cast_add,Nat.cast_one] at h2
  unfold slack at lo hi
  have hR : 31 ≤ R := hr
  have hK := Nat.floor_le (by linarith : 0 ≤ R/108)
  have h3 : ((⌊R/108⌋₊ : ℕ) : ℝ) ≤ j := by dsimp [R] at *; linarith
  have h4 : ⌊R/108⌋₊ ≤ j := by exact_mod_cast h3
  constructor
  · refine ⟨count S.b ⌊w⌋₊+1,?_,?_,?_⟩
    · rw [Nat.cast_add,Nat.cast_one]; linarith
    · rw [Nat.cast_add,Nat.cast_one]; dsimp [R] at *; linarith
    · intro k hk
      exact above_run S habove (le_trans (by exact_mod_cast hk) hK)
  · refine ⟨j - ⌊R/108⌋₊,?_,?_,?_⟩
    · rw [Nat.cast_sub h4]; dsimp [R] at *; linarith
    · rw [Nat.cast_sub h4]; dsimp [R] at *; linarith
    · intro k hk
      change k ≤ ⌊R/108⌋₊ at hk
      apply below_run S (k := ⌊R/108⌋₊ - k)
      · rw [show j - ⌊R/108⌋₊ + k + (⌊R/108⌋₊ - k) = j by omega]
        exact hbelow
      exact le_trans (by exact_mod_cast Nat.sub_le ⌊R/108⌋₊ k) hK

#print axioms Kimberling.location
#print axioms Kimberling.finite_blocks

end
end Kimberling
