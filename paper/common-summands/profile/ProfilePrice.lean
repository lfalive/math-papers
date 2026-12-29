import ProfileGram
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
namespace ShortProfile

def overlap (B : Finset ℕ) (D : ℕ) :=
  ∑ a ∈ range D, ∑ c ∈ (range D).erase a,
    (((B ×ˢ B).filter (fun uv => uv.1+a = uv.2+c)).card:ℝ)
def sectionAt (B : Finset ℕ) (D t : ℕ) := B.filter fun v => v ≤ t ∧ t < v+D

theorem fibers (D t v : ℕ) (S : Finset ℕ) (h : S ⊆ range D) :
    (∑ c ∈ S, if t = v+c then (1:ℝ) else 0) ≤
    (if v ≤ t ∧ t < v+D then (1:ℝ) else 0) := by
  rw [sum_boole]
  split
  · exact_mod_cast (card_le_one.mpr (by
      intro a ha b hb
      have h₁ := (mem_filter.mp ha).2
      have h₂ := (mem_filter.mp hb).2
      omega) : (S.filter (fun c => t = v+c)).card ≤ 1)
  next hh =>
    have he : S.filter (fun c => t = v+c) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      have ht := (mem_filter.mp hc).2
      have hd := mem_range.mp (h (mem_filter.mp hc).1)
      omega
    simp [he]

theorem overlap_bound (B : Finset ℕ) (D : ℕ) {w : ℝ}
    (hw : ∀ t, ((sectionAt B D t).card:ℝ) ≤ w) :
    overlap B D ≤ D*(B.card*w) := by
  unfold overlap
  have hh : (D:ℝ)*(B.card*w) = ∑ _ ∈ range D, ∑ _ ∈ B, w := by simp
  rw [hh]
  apply sum_le_sum
  intro a _
  simp only [← sum_boole,sum_product]
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  rw [sum_comm]
  apply le_trans _ (hw (u+a))
  rw [sectionAt,← sum_boole]
  apply sum_le_sum
  intro v _
  exact fibers D (u+a) v _ (erase_subset ..)

theorem overlap_cost (B : Finset ℕ) (D : ℕ) {n Y R : ℝ} (hn : 0 < n)
    (hB : (B.card:ℝ) ≤ R*Y)
    (hW : ∀ t, n*((sectionAt B D t).card:ℝ) ≤ D*(R*Y)) :
    n * overlap B D ≤ R^2 * (D*Y)^2 := by
  have hw (t : ℕ) := (le_div_iff₀ hn).mpr ((mul_comm ..).trans_le (hW t))
  have hu := mul_le_mul_of_nonneg_left (overlap_bound B D hw) hn.le
  apply le_trans hu
  rw [show n*(D*(B.card*(D*(R*Y)/n))) = (D:ℝ)^2*(B.card*(R*Y)) by
    rw [← mul_div_assoc,← mul_div_assoc,mul_div_cancel₀ _ hn.ne']
    ring]
  have hp : 0 ≤ R*Y := le_trans (by positivity) hB
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hp) (sq_nonneg (D:ℝ)) using 1
  ring

#print axioms fibers
#print axioms overlap_bound
#print axioms overlap_cost
end ShortProfile
