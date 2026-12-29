import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
open Finset
open scoped Classical
noncomputable section
namespace GridCore

variable {α β : Type} (V : Finset β) (P Q : Finset α) (f : α → Bool → β)

def choices (D : Finset β) (v : β) :=
  P.filter fun p => ∃ b, f p b = v ∧ f p (!b) ∉ D

def dead (t : ℕ) (D : Finset β) : Prop := ∀ v ∈ D,
  (choices P f D v).card ≤ t ∨ (choices Q f D v).card ≤ t

def safe (t : ℕ) (D : Finset β) : Prop := ∀ v ∈ V, v ∉ D →
  t < (choices P f D v).card ∧ t < (choices Q f D v).card

theorem anti {D E : Finset β} (h : D ⊆ E) (v : β) :
    choices P f E v ⊆ choices P f D v := by
  intro x hx
  obtain ⟨hp,b,hb,hn⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hp,b,hb,fun h' => hn (h h')⟩

theorem remove {D : Finset β} {t : ℕ} (hd : dead P Q f t D) {v : β}
    (hn : v ∉ D)
    (h : (choices P f D v).card ≤ t ∨ (choices Q f D v).card ≤ t) :
    dead P Q f t (insert v D) ∧ (insert v D).card = D.card+1 := by
  refine ⟨?_,card_insert_of_notMem hn⟩
  intro w hw
  have hh : (choices P f D w).card ≤ t ∨ (choices Q f D w).card ≤ t := by
    rcases mem_insert.mp hw with rfl|h'
    · exact h
    exact hd w h'
  exact hh.imp (fun e => (card_le_card (anti P f (subset_insert v D) w)).trans e)
    fun e => (card_le_card (anti Q f (subset_insert v D) w)).trans e

theorem prune {m t : ℕ} (hs : ∀ D ⊆ V, D.card = m → ¬dead P Q f t D) :
    ∃ D ⊆ V, D.card < m ∧ safe V P Q f t D := by
  have aux (i : ℕ) (hi : i ≤ m) :
      (∃ D ⊆ V, D.card < i ∧ safe V P Q f t D) ∨ (∃ D ⊆ V, D.card = i ∧ dead P Q f t D) := by
    induction i with
    | zero => exact Or.inr ⟨∅,empty_subset _,card_empty,by simp [dead]⟩
    | succ i ih =>
      rcases ih (by omega) with ⟨D,hD,hc,hd⟩|⟨D,hD,hc,hd⟩
      · exact Or.inl ⟨D,hD,by omega,hd⟩
      by_cases h : safe V P Q f t D
      · exact Or.inl ⟨D,hD,by omega,h⟩
      unfold safe at h
      push Not at h
      obtain ⟨v,hv,hn,hb⟩ := h
      obtain ⟨h₁,h₂⟩ := remove P Q f hd hn (by omega)
      exact Or.inr ⟨insert v D,insert_subset hv hD,by omega,h₁⟩
  rcases aux m le_rfl with h|⟨D,hD,hc,hd⟩
  · exact h
  exact (hs D hD hc hd).elim

#print axioms anti
#print axioms remove
#print axioms prune
end GridCore
