import KGap

namespace Kimberling

variable (S : System)

theorem deviations_holder {α : ℝ} (hα : Balance α) (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    |da S (j+k) - da S j| ≤ 225 * (k : ℝ)^α ∧
    |db S (j+k) - db S j| ≤ 112 * (k : ℝ)^α ∧
    |dc S (j+k) - dc S j| ≤ 337 * (k : ℝ)^α := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr := Real.one_le_rpow hk' hα.1.le
  have hA : |da S (j+k) - da S j| ≤ 225 * (k : ℝ)^α := by
    have h := abs_le.mp (middle_holder S hα (j-1) k hk)
    have h1 : (2 : ℝ) * S.b (j-1) ≤ S.a j := by
      have := aLower S (j-1)
      rw [Nat.sub_add_cancel hj] at this
      exact_mod_cast this
    have h2 : (S.a j : ℝ) ≤ 2 * S.b (j-1) + 1 := by
      have := aUpper S (j-1)
      rw [Nat.sub_add_cancel hj] at this
      exact_mod_cast this
    have h3 : (2 : ℝ) * S.b (j-1+k) ≤ S.a (j+k) := by
      have := aLower S (j-1+k)
      rw [show j-1+k+1=j+k by omega] at this
      exact_mod_cast this
    have h4 : (S.a (j+k) : ℝ) ≤ 2 * S.b (j-1+k) + 1 := by
      have := aUpper S (j-1+k)
      rw [show j-1+k+1=j+k by omega] at this
      exact_mod_cast this
    unfold db at h
    unfold da
    rw [Nat.cast_add] at h
    rw [Nat.cast_add,abs_le]
    constructor <;> linarith
  have hB := middle_holder S hα j k hk
  refine ⟨hA,hB,?_⟩
  rw [abs_le] at hA hB ⊢
  unfold da at hA
  unfold db at hB
  unfold dc
  rw [cEq,cEq]
  simp only [Nat.cast_add] at hA hB ⊢
  constructor <;> linarith

theorem stable_sign {α : ℝ} (hα : Balance α) {j k : ℕ} (hj : 1 ≤ j) {R W : ℝ}
    (hw : W ≤ R/24) (hk : (k : ℝ)^α ≤ R/8088) :
    (Above S j (R/12) → Above S (j+k) W) ∧ (Below S j (R/12) → Below S (j+k) W) := by
  by_cases h : 1 ≤ k
  · obtain ⟨ha,hb,hc⟩ := deviations_holder S hα j k hj h
    rw [abs_le] at ha hb hc
    unfold Above Below
    constructor <;> intro hy <;> exact ⟨by linarith,by linarith,by linarith⟩
  have e : k = 0 := by omega
  have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) k) α
  rw [e,Nat.add_zero]
  unfold Above Below
  constructor <;> intro hy <;> exact ⟨by linarith,by linarith,by linarith⟩

#print axioms Kimberling.deviations_holder
#print axioms Kimberling.stable_sign

end Kimberling
