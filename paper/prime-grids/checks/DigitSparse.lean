import DigitEnergy
open Finset
open scoped Classical
noncomputable section
namespace GridCore
variable {α β : Type} (V : Finset β) (P Q : Finset α) (f : α → Bool → β)
def ends (p : α) := (f p true, f p false)
def matrix (x y : β) : ℕ := if (x,y) ∈ P.image (ends f) then 1 else 0

theorem internal_mass {D : Finset β} (hi : Function.Injective (ends f)) :
    (inside P f D).card ≤ ∑ z ∈ D, ∑ x ∈ D, matrix P f x z := by
  rw [sum_comm,← sum_product' (f:=fun x z => matrix P f x z)]
  unfold matrix
  rw [← card_image_of_injective _ hi,← card_filter]
  apply card_le_card
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hx',hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hw _,hw _⟩,mem_image.mpr ⟨x,hx',rfl⟩⟩

theorem sparse {D : Finset β} (hi : Function.Injective (ends f)) (hd : D ⊆ V) :
    (inside P f D).card^8 ≤ D.card^10 * fourth V (matrix P f) :=
  (Nat.pow_le_pow_left (internal_mass P f hi) _).trans (concentrate hd _)

theorem dense_core {m d t s : ℕ} (hi : Function.Injective (ends f))
    (hp : m^10 * fourth V (matrix P f) ≤ s^8)
    (hq : m^10 * fourth V (matrix Q f) ≤ s^8)
    (hc : m*t + losses V P f d + losses V Q f d + 4*s < m*d) :
    ∃ D ⊆ V, D.card < m ∧ safe V P Q f t D := by
  apply prune
  intro D hd hm ha
  have bound (S : Finset α) (h : m^10 * fourth V (matrix S f) ≤ s^8) :
      (inside S f D).card ≤ s := by
    have hu := sparse V S f hi hd
    rw [hm] at hu
    exact le_of_not_gt fun h' =>
      (hu.trans h).not_gt (Nat.pow_lt_pow_left h' (by decide))
  have ht := cut V P Q f ha hd d
  rw [hm] at ht
  linarith only [ht,bound P hp,bound Q hq,hc]

#print axioms internal_mass
#print axioms sparse
#print axioms dense_core
end GridCore
