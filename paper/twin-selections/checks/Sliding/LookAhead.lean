import PhaseShift

namespace Sliding
open Finset
variable {α : Type*}

/-- Finite second-moment estimate with an explicit loss from halving the mean. -/
theorem fewer (U : Finset α) (X : α → ℝ) (μ : ℝ) (hp : 0 < μ)
    (hv : (∑ u ∈ U, (X u-μ)^2) ≤ U.card * μ) :
    ((U.filter (fun u => X u < μ/2)).card:ℝ)*μ ≤ 4*U.card := by
  let S := U.filter (fun u => X u < μ/2)
  have h1 : (S.card:ℝ)*(μ/2)^2 ≤ (U.card:ℝ)*μ := by
    calc
      _ = ∑ _u ∈ S, (μ/2)^2 := by simp
      _ ≤ ∑ u ∈ S, (X u-μ)^2 := by
        apply sum_le_sum
        intro u hu
        have hx := (mem_filter.mp hu).2
        have h := pow_le_pow_left₀ (show 0 ≤ μ/2 by positivity)
          (show μ/2 ≤ μ-X u by linarith) 2
        rw [sub_sq_comm] at h
        exact h
      _ ≤ ∑ u ∈ U, (X u-μ)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ _ := hv
  change (S.card:ℝ)*μ ≤ _
  apply le_of_mul_le_mul_right _ hp
  linarith

/-- Counting the total number of failing pairs of adjacent block choices
is enough to preserve the one-block invariant. -/
theorem nextBlock (U : Finset α) (hu : U.Nonempty)
    (bad : α → Prop) [DecidablePred bad] (m : α → ℕ) (V : ℕ) (hv : 0 < V)
    (huBad : 4*(U.filter bad).card ≤ U.card)
    (huv : 8*(∑ u ∈ U, m u) ≤ U.card*V) :
    ∃ u ∈ U, ¬bad u ∧ 4*m u ≤ V := by
  by_contra! h
  have hc : U.card*V ≤ (U.filter bad).card*V + 4*(∑ u ∈ U, m u) := by
    calc
      _ = ∑ _u ∈ U, V := by simp
      _ ≤ ∑ u ∈ U, ((if bad u then V else 0) + 4*m u) := by
        apply sum_le_sum
        intro u hm
        by_cases hb : bad u
        · simp [hb]
        have h' := h u hm hb
        simp [hb,h'.le]
      _ = _ := by rw [sum_add_distrib, ← sum_filter, ← mul_sum]; simp
  have h1 := Nat.mul_le_mul_right V huBad
  rw [mul_assoc] at h1
  have h2 := Nat.mul_pos (card_pos.mpr hu) hv
  omega

end Sliding
#print axioms Sliding.fewer
#print axioms Sliding.nextBlock
