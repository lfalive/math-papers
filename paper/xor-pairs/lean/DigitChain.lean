import DigitFlags
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
namespace DigitWindow
open Finset

/-- Both adjacent changes next to each chosen digit. -/
def marked (I : Finset ℕ) := I ∪ I.image Nat.succ

/-- A bound for lengths of runs, expressed by a missing bit in each interval. -/
def short (I : Finset ℕ) (L : ℕ) := ∀ i ∈ I, ∃ j ≤ L, i+j ∉ I

theorem run_cover (I : Finset ℕ) (L : ℕ) (h : short I L) :
    I ⊆ ((marked I \ I) ×ˢ range L).image (fun p => p.1-(p.2+1)) := by
  intro i hi
  have he : ∃ j, i+j ∉ I := by obtain ⟨j,_,hj⟩ := h i hi; exact ⟨j,hj⟩
  let k := Nat.find he
  have hk : i+k ∉ I := Nat.find_spec he
  have hp : 0<k := by by_contra! ht; rw [show k=0 by omega,Nat.add_zero] at hk; contradiction
  have hl : k ≤ L := by
    obtain ⟨j,hj,hh⟩ := h i hi
    exact le_trans (Nat.find_min' he hh) hj
  have hm : i+(k-1) ∈ I := by
    by_contra hn
    have he' : k ≤ k-1 := Nat.find_min' he hn
    omega
  have hs : i+k ∈ marked I \ I := by
    refine mem_sdiff.mpr ⟨mem_union.mpr (.inr ?_),hk⟩
    exact mem_image.mpr ⟨_,hm,by omega⟩
  exact mem_image.mpr ⟨(i+k,k-1),mem_product.mpr ⟨hs, mem_range.mpr (by omega)⟩,by dsimp;omega⟩

theorem marked_card (I : Finset ℕ) (L : ℕ) (h : short I L) :
    (L+1) * I.card ≤ L * (marked I).card := by
  have ht := (card_le_card (run_cover I L h)).trans card_image_le
  rw [card_product,card_range,card_sdiff_of_subset (show I ⊆ marked I from subset_union_left)] at ht
  have hm : I.card ≤ (marked I).card := card_le_card subset_union_left
  rw [Nat.sub_mul] at ht
  have := Nat.mul_le_mul_right L hm
  rw [Nat.succ_mul, Nat.mul_comm L, Nat.mul_comm L]
  omega

theorem missed_edges (I E : Finset ℕ) :
    ((marked I) ∩ E).card ≤ 2*(I.filter (fun i => i ∈ E ∨ i+1 ∈ E)).card := by
  let J := I.filter (fun i => i ∈ E ∨ i+1 ∈ E)
  have h : marked I ∩ E ⊆ marked J := by
    intro x hx
    obtain ⟨h,he⟩ := mem_inter.mp hx
    rcases mem_union.mp h with ht|ht
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ht,.inl he⟩))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,.inr he⟩,rfl⟩))
  have hh : (marked J).card ≤ J.card + J.card :=
    le_trans (card_union_le _ _) (Nat.add_le_add_left card_image_le _)
  rw [two_mul]
  exact le_trans (card_le_card h) hh

#print axioms marked_card
#print axioms missed_edges
end DigitWindow
