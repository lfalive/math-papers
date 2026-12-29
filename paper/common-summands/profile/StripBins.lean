import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace RoughBins
variable {ι κ : Type} [DecidableEq κ] (S : Finset ι) (F : Finset κ) (l : ι → κ)
  (a : ι → ℝ)

def deficit := ∑ b ∈ F, max 0 (-(∑ x ∈ S.filter (fun x => l x = b), a x))

theorem each (P : Finset ι) (h : ∀ x ∈ P, |a x| ≤ 1) :
    2*max 0 (-(∑ x ∈ P, a x)) ≤ P.card - ∑ x ∈ P, a x := by
  have hh := (abs_sum_le_sum_abs a P).trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  rcases le_total 0 (-(∑ x ∈ P, a x)) with hs|hs
  · rw [max_eq_right hs]
    linarith only [(abs_le.mp hh).1]
  rw [max_eq_left hs]
  linarith only [(abs_le.mp hh).2]

theorem half (h : ∀ x ∈ S, |a x| ≤ 1) :
    2*deficit S F l a ≤ ∑ x ∈ S.filter (fun x => l x ∈ F), (1-a x) := by
  rw [deficit,mul_sum]
  have hs (b : κ) : 2*max 0 (-(∑ x ∈ S.filter (fun x => l x = b), a x)) ≤
      ∑ x ∈ S.filter (fun x => l x = b), (1-a x) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    exact each a _ fun x hx => h x (mem_filter.mp hx).1
  apply le_trans (sum_le_sum (fun b _ => hs b))
  simp only [sum_filter]
  rw [sum_comm]
  simp

/-- The deficit is controlled by two nested rough counts and just two
signed sums. No simultaneous estimates on the individual bins are required. -/
theorem nested [DecidableEq ι] (h : ∀ x ∈ S, |a x| ≤ 1) (lo hi : Finset ι)
    (he : S.filter (fun x => l x ∈ F) = hi \ lo) (hs : lo ⊆ hi) :
    2*deficit S F l a ≤ ((hi.card:ℝ)-lo.card) -
      ((∑ x ∈ hi, a x) - ∑ x ∈ lo, a x) := by
  have hh := half S F l a h
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hs,
      Nat.cast_sub (card_le_card hs),sum_sdiff_eq_sub hs] at hh
  exact hh

#print axioms half
#print axioms nested
end RoughBins
