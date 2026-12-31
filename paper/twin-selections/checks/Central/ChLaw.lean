import ChLayer
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Logic.Equiv.Basic

/-! Leave all choices outside the current support free. The factor in Law
counts the unused coordinates, even when both signs are included. -/
open Finset
namespace ChainCount

def Law (n m L b : ℕ) (h : ℤ → ℤ) : Prop :=
  ∃ f, Upper n m f ∧ ∀ y, h y = (L:ℤ)^b * f y

def peak (n m : ℕ) : ℤ :=
  strip n m (n*((m:ℤ)-1)/2) 1

theorem Law.grow {n m L b : ℕ} {h g : ℤ → ℤ}
    (hl : 0 < L) (s : Law n m L (b+1) h)
    {A : Finset ℤ} (ha : A.card = m)
    (e : ∀ y, L * g y = ∑ x ∈ A, h (y-x)) :
    Law (n+1) m L b g := by
  obtain ⟨f,hf,he⟩ := s
  refine ⟨_, convolve hf A ha, fun y => ?_⟩
  apply mul_left_cancel₀ (show (L:ℤ) ≠ 0 by omega)
  rw [e]
  simp_rw [he,pow_succ',← mul_sum]
  rw [mul_assoc]

theorem Law.bound {n m L b : ℕ} {h : ℤ → ℤ} (s : Law n m L b h) (y : ℤ) :
    h y ≤ (L:ℤ)^b * peak n m := by
  obtain ⟨f,hf,he⟩ := s
  rw [he]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.pow_nonneg (by omega))
  have hh := hf {y} (singleton_nonempty y) (n*((m:ℤ)-1)/2) (by
    rw [card_singleton,Nat.cast_one,add_sub_cancel_right]
    unfold Mid
    omega)
  simpa [peak] using hh

variable {α : Type} [DecidableEq α] [Fintype α] {L : ℕ}

def exchange (i : α) : ((α → Fin L) × Fin L) ≃ ((α → Fin L) × Fin L) where
  toFun z := (Function.update z.1 i z.2,z.1 i)
  invFun z := (Function.update z.1 i z.2,z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

def count (s : Finset α) (u : α → Fin L → ℤ) (y : ℤ) : ℤ :=
  ∑ z : α → Fin L, if y = ∑ i ∈ s, u i (z i) then 1 else 0

theorem count_nil (u : α → Fin L → ℤ) (y : ℤ) :
    count ∅ u y = (L:ℤ)^Fintype.card α * (if y = 0 then 1 else 0) := by
  by_cases hy : y=0
  · subst y
    simp [count]
  · simp [count, hy]

theorem count_insert {s : Finset α} {i : α} (hi : i ∉ s)
    (u : α → Fin L → ℤ) (y : ℤ) :
    L * count (insert i s) u y = ∑ x : Fin L, count s u (y - u i x) := by
  let F (z : (α → Fin L) × Fin L) : ℤ :=
    if y = ∑ j ∈ insert i s, u j (z.1 j) then 1 else 0
  have h := (exchange (L:=L) i).sum_comp F
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right F] at h
  have hh : ∀ x : Fin L, ∑ z : α → Fin L, F (z,x) = count (insert i s) u y :=
    fun _ => rfl
  simp_rw [hh] at h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [← h]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  have he : ∑ j ∈ s, u j (Function.update z i x j) = ∑ j ∈ s, u j (z j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
  simp only [F,exchange,Equiv.coe_fn_mk,sum_insert hi,Function.update_self,he]
  simp only [sub_eq_iff_eq_add']

theorem count_law {u : α → Fin L → ℤ} (hu : ∀ i, Function.Injective (u i))
    (hl : 0 < L) (s : Finset α) :
    Law s.card L L (Fintype.card α - s.card) (count s u) := by
  induction s using Finset.induction_on with
  | empty => rw [card_empty,Nat.sub_zero]; exact ⟨_,atom L,count_nil u⟩
  | @insert i s hi ih =>
    have hs := (insert i s).card_le_univ
    rw [card_insert_of_notMem hi] at hs ⊢
    rw [show Fintype.card α-s.card=Fintype.card α-(s.card+1)+1 by omega] at ih
    refine ih.grow hl (A := univ.image (u i)) (by
      rw [card_image_of_injective _ (hu i),card_univ,Fintype.card_fin]) (fun y => ?_)
    rw [count_insert hi,sum_image (hu i).injOn]

end ChainCount

#print axioms ChainCount.Law.grow
#print axioms ChainCount.Law.bound
#print axioms ChainCount.count_nil
#print axioms ChainCount.count_insert
#print axioms ChainCount.count_law
