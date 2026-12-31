import RbBlocks

/-! A single large-block cutoff and a local binomial moment control
the number of successful subintervals. No rounding or division. -/
open Finset
namespace RankSpacing

theorem one_block {v m : ℕ} (h : v≤m) (r T a : ℕ) :
    v * T.choose r ≤ (a + if a ≤ v then T else 0) * T.choose r +
     m.choose (r+1) * (r+1) := by
  by_cases h1 : a ≤ v
  · rw [ite_eq_left h1]
    by_cases h2 : v ≤ T
    · exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    apply Nat.le_add_left_of_le
    rw [←Nat.add_one_mul_choose_eq]
    exact Nat.mul_le_mul h (Nat.choose_le_choose _ (by omega))
  rw [ite_eq_right h1,add_zero]
  exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (by omega))

theorem many_blocks {B : Finset ℕ} {v m : ℕ → ℕ} (h : ∀ b∈B, v b ≤ m b)
    (r T a : ℕ) :
    (∑ b∈B, v b) * T.choose r ≤
      (B.card*a+(B.filter fun b => a ≤ v b).card*T)*T.choose r +
      (∑ b∈B, (m b).choose (r+1))*(r+1) := by
  have e := sum_le_sum (s:=B) fun b hb => one_block (h b hb) r T a
  rw [sum_add_distrib,←sum_mul,←sum_mul,←sum_mul,sum_add_distrib,←sum_filter] at e
  simpa only [sum_const,Nat.nsmul_eq_mul] using e

def anchors (A : Finset ℕ) (a b : ℕ) := (starts (A ∩ Ico a b)).card

def passes (A : Finset ℕ) (a b t : ℕ) :=
  ∃ Y ⊆ A ∩ Ico a b, t ≤ Y.card ∧ splitBy A Y

open scoped Classical
noncomputable section
def successful (B : Finset ℕ) (A : Finset ℕ) (l u : ℕ → ℕ) (t : ℕ) :=
  B.filter fun b => passes A (l b) (u b) t

theorem block_density (n : ℕ) (B : Finset ℕ) (l u : ℕ → ℕ) (r T t : ℕ) :
    (∑ b∈B, anchors (ranks n) (l b) (u b)) * T.choose r ≤
      (B.card*t + (successful B (ranks n) l u t).card*T)*T.choose r +
      moment B (fun b => Ico (l b) (u b)) (r+1) n*(r+1) := by
  have e : successful B (ranks n) l u t =
      B.filter fun b => t ≤ anchors (ranks n) (l b) (u b) := by
    ext b
    rw [successful,mem_filter,mem_filter,passes,anchors,block_iff]
  rw [e]
  exact many_blocks (m:=fun b => (ranks n ∩ Ico (l b) (u b)).card)
    (fun _ _ => card_le_card (filter_subset _ _)) r T t

end
end RankSpacing

#print axioms RankSpacing.one_block
#print axioms RankSpacing.many_blocks
#print axioms RankSpacing.block_density
