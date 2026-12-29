import SparseDual
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace SparseTransfer
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def ind (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0
omit [Fintype G] [AddCommGroup G] in
lemma ind_pos (S : Finset G) (x : G) : 0 ≤ ind S x := by
  unfold ind
  split <;> simp

omit [AddCommGroup G] in
lemma ind_sum (S : Finset G) (f : G → ℝ) : ∑ x, ind S x * f x = ∑ x ∈ S, f x := by
  simp [ind,ite_mul]

lemma count (S : Finset G) (t : G) :
    corr (ind S) t = ((S.filter fun x => x+t ∈ S).card : ℝ) := by
  rw [corr,ind_sum S (fun x => ind S (x+t))]
  simp [ind]

omit [DecidableEq G] in
lemma reflect (f : G → ℝ) (t : G) : corr f (-t) = corr f t := by
  unfold corr
  rw [← shift_sum (fun x => f x * f (x + -t)) t]
  simp only [add_neg_cancel_right,mul_comm]

omit [DecidableEq G] in
lemma max_corr (f : G → ℝ) (t : G) : corr f t ≤ energy f := by
  have hh := shift_sum (fun x => f x ^ 2) t
  have he : 2*corr f t ≤ energy f + ∑ x, f (x+t)^2 := by
    rw [corr,energy,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    nlinarith only [sq_nonneg (f x - f (x+t))]
  rw [hh] at he
  unfold energy at *
  linarith only [he]






omit [Fintype G] [AddCommGroup G] in
lemma union_bound (S T : Finset G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S ∪ T, f x ≤ (∑ x ∈ S, f x) + ∑ x ∈ T, f x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => hf x)

def gaps (S : Finset G) := (S ×ˢ S).image fun p => p.1 - p.2

omit [Fintype G] in
lemma gap_mem {S : Finset G} {x t : G} (hx : x ∈ S) (ht : x+t ∈ S) : t ∈ gaps S :=
  mem_image.mpr ⟨(x+t,x),mem_product.mpr ⟨ht,hx⟩,add_sub_cancel_left x t⟩

lemma gap_support {S : Finset G} {t : G} (h : t ∉ gaps S) : corr (ind S) t = 0 := by
  have he : (S.filter fun x => x+t ∈ S) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact h (gap_mem hx ht)
  rw [count,he,card_empty,Nat.cast_zero]

lemma support_twice {S : Finset G} {t : G} (h : t ∉ gaps (gaps S)) :
    corr (corr (ind S)) t = 0 := by
  rw [corr]
  apply sum_eq_zero
  intro x _
  by_cases hx : x ∈ gaps S
  · have ht : x+t ∉ gaps S := fun hh => h (gap_mem hx hh)
    rw [gap_support ht,mul_zero]
  rw [gap_support hx,zero_mul]

#print axioms support_twice
#print axioms count
#print axioms max_corr
end SparseTransfer
