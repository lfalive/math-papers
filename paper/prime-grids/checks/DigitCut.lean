import DigitCore
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
open scoped Classical
noncomputable section
namespace GridCore
variable {α β : Type} (V : Finset β) (P Q : Finset α) (f : α → Bool → β)

def degree (v : β) := (choices P f ∅ v).card
def inside (D : Finset β) := P.filter fun p => ∀ b, f p b ∈ D
def losses (d : ℕ) := ∑ v ∈ V, (d - degree P f v)

theorem local_bound (D : Finset β) (v : β) :
    degree P f v ≤ (choices P f D v).card +
    ((inside P f D).filter fun p => ∃ b, f p b = v).card ∨ v ∉ D := by
  by_cases hv : v ∈ D
  · left
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro p hp
    obtain ⟨hp,b,he,_⟩ := mem_filter.mp hp
    rw [mem_union]
    by_cases h : f p (!b) ∈ D
    · right
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp,?_⟩,b,he⟩
      intro c
      cases b <;> cases c <;> simp_all
    left
    exact mem_filter.mpr ⟨hp,b,he,h⟩
  exact Or.inr hv

def internalDegree (D : Finset β) (v : β) :=
  ((inside P f D).filter fun p => ∃ b, f p b = v).card

theorem total (D : Finset β) :
    ∑ v ∈ D, internalDegree P f D v ≤ 2*(inside P f D).card := by
  simp only [internalDegree,card_filter]
  rw [sum_comm]
  apply le_trans (b:=∑ _p ∈ inside P f D, 2)
  · apply sum_le_sum
    intro p _
    rw [← card_filter]
    apply le_trans (b:=({f p true,f p false} : Finset β).card)
    · apply card_le_card
      intro v hv
      obtain ⟨_,b,he⟩ := mem_filter.mp hv
      cases b <;> simp [← he]
    simpa using card_insert_le (f p true) {f p false}
  simp [Nat.mul_comm]

theorem cut {D : Finset β} {t : ℕ} (hd : dead P Q f t D) (hD : D ⊆ V) (d : ℕ) :
    D.card * d ≤ D.card * t + losses V P f d + losses V Q f d +
      2 * (inside P f D).card + 2 * (inside Q f D).card := by
  have h : (∑ _v ∈ D, d) ≤ ∑ v ∈ D,
      (t + (d - degree P f v) + (d - degree Q f v) +
       internalDegree P f D v + internalDegree Q f D v) := by
    apply sum_le_sum
    intro v hv
    rcases hd v hv with h|h
    · have hx := (local_bound P f D v).resolve_right (by tauto)
      unfold internalDegree
      omega
    have hx := (local_bound Q f D v).resolve_right (by tauto)
    unfold internalDegree
    omega
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h
  have hl (S : Finset α) : ∑ v ∈ D, (d - degree S f v) ≤ losses V S f d :=
    sum_le_sum_of_subset_of_nonneg hD (by intros;omega)
  linarith only [h,hl P,hl Q,total P f D,total Q f D]

#print axioms local_bound
#print axioms total
#print axioms cut
end GridCore
