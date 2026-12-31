import ChVolume
import Mathlib.Data.Finset.Max

/-! A short proof of the sharp concentration bound. Peeling one row and
one column of an ordered rectangle uses exactly one chain of differences. -/
open Finset
namespace ChainCount

def Upper (n L : ℕ) (f : ℤ → ℤ) : Prop :=
  ∀ (S : Finset ℤ), S.Nonempty → ∀ r : ℤ,
  Mid r (n * ((L:ℤ)-1) + S.card - 1) →
    ∑ y ∈ S, f y ≤ strip n L r S.card

theorem row_col {T A : Finset ℤ} (ht : T.Nonempty) (ha : A.Nonempty)
    (f : ℤ → ℤ) :
    ∃ D : Finset ℤ, D.Nonempty ∧ (D.card:ℤ) = T.card + (A.card:ℤ) - 1 ∧
      ∑ y ∈ T, ∑ x ∈ A, f (y-x) = ∑ z ∈ D, f z +
      ∑ y ∈ T.erase (T.min' ht), ∑ x ∈ A.erase (A.min' ha), f (y-x) := by
  let u := T.min' ht
  let v := A.min' ha
  have hu : u ∈ T := T.min'_mem ht
  have hv : v ∈ A := A.min'_mem ha
  have hd : Disjoint (A.image (u - ·)) ((T.erase u).image (· - v)) := by
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp hw
    have hx' : v ≤ x := A.min'_le x hx
    have hy' : u < y := T.min'_lt_of_mem_erase_min' ht hy
    omega
  have hi : Function.Injective (u - ·) := fun _ _ h => by dsimp at h; omega
  have hj : Function.Injective (· - v) := fun _ _ h => by dsimp at h; omega
  refine ⟨A.image (u - ·) ∪ (T.erase u).image (· - v),?_,?_,?_⟩
  · exact ⟨u-v,mem_union_left _ (mem_image_of_mem _ hv)⟩
  · rw [card_union_of_disjoint hd,card_image_of_injective _ hi,card_image_of_injective _ hj,
        card_erase_of_mem hu]
    have h := card_pos.mpr ht
    omega
  · rw [sum_union hd,sum_image hi.injOn,sum_image hj.injOn,add_assoc,←sum_add_distrib,
        ← add_sum_erase T _ hu]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun y _ => ?_)
    exact (add_sum_erase A (fun x => f (y-x)) hv).symm

theorem rectangle {n L : ℕ} {f : ℤ → ℤ} (h : Upper n L f)
    (T A : Finset ℤ) (r : ℤ)
    (hr : Mid r (n * ((L:ℤ)-1) + T.card + A.card - 2)) :
    ∑ y ∈ T, ∑ x ∈ A, f (y-x) ≤ slab n L r T.card A.card := by
  induction T using Finset.strongInductionOn generalizing A r with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|ht
    · simp [he,(slab_zero n L r A.card).2]
    rcases A.eq_empty_or_nonempty with he|ha
    · simp [he,(slab_zero n L r T.card).1]
    obtain ⟨D,hd,hk,he⟩ := row_col ht ha f
    have ht' := T.min'_mem ht
    have ha' := A.min'_mem ha
    have t : ((T.erase (T.min' ht)).card:ℤ) = T.card - (1:ℤ) := by
      rw [card_erase_of_mem ht']
      have := card_pos.mpr ht
      omega
    have a : ((A.erase (A.min' ha)).card:ℤ) = A.card - (1:ℤ) := by
      rw [card_erase_of_mem ha']
      have := card_pos.mpr ha
      omega
    have hx := h D hd r (by unfold Mid at *; omega)
    rw [hk] at hx
    rw [he,slab_step]
    refine add_le_add hx ?_
    rw [← t, ← a]
    exact ih _ (erase_ssubset ht') _ _ (by unfold Mid at *; omega)

theorem convolve {n L : ℕ} {f : ℤ → ℤ} (h : Upper n L f)
    (A : Finset ℤ) (ha : A.card = L) :
    Upper (n+1) L (fun y => ∑ x ∈ A, f (y-x)) := by
  intro T _ r hr
  have h' := rectangle h T A r (by
    rw [ha]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hr
    unfold Mid at *
    omega)
  rwa [ha,slab_add] at h'

theorem atom (L : ℕ) :
    Upper 0 L (fun y => if y=0 then 1 else 0) := by
  intro S hs r hr
  simp only [Nat.cast_zero,zero_mul,zero_add] at hr
  rw [strip_nil L r S.card (by have := card_pos.mpr hs; omega) hr, sum_ite_eq']
  split <;> omega

end ChainCount

#print axioms ChainCount.row_col
#print axioms ChainCount.rectangle
#print axioms ChainCount.convolve
#print axioms ChainCount.atom
