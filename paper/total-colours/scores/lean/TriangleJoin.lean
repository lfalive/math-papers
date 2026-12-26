import OneCut
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! The join of t disjoint triangles with an independent set of size 3t−1. -/
namespace FixedTotals.TriangleJoin
open Finset
open scoped Classical
noncomputable section

variable {t : ℕ}

abbrev Low (t : ℕ) := Fin (3*t-1)
abbrev Point (t : ℕ) := (Low t) ⊕ (Fin t × Fin 3)

def link : Point t → Point t → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (i,k), .inr (j,l) => i = j ∧ k ≠ l

def graph (t : ℕ) : SimpleGraph (Point t) where
  Adj := link
  symm := by
    constructor
    rintro (i|⟨i,k⟩) (j|⟨j,l⟩) <;> simp [link,eq_comm]
  loopless := by
    constructor
    rintro (i|⟨i,k⟩) <;> simp [link]

lemma count (A : Mat (Point t)) (v : Point t) :
    row A v = (∑ i : Low t, tick (A v (.inl i))) +
      ∑ j : Fin t, ∑ l : Fin 3, tick (A v (.inr (j,l))) := by
  rw [row_eq,Fintype.sum_sum_type,Fintype.sum_prod_type]

lemma low_row (u : Low t) : row (graph t).Adj (.inl u) = 3*t := by
  rw [count]
  simp [graph,link,tick,mul_comm]

lemma high_row (ht : 2 ≤ t) (i : Fin t) (k : Fin 3) :
    row (graph t).Adj (.inr (i,k)) = 3*t+1 := by
  rw [count]
  have he : ∀ j : Fin t, (∑ l : Fin 3, tick (link (.inr (i,k)) (.inr (j,l)))) =
      if i=j then 2 else 0 := by
    intro j
    by_cases hj : i=j
    · subst j
      simp [link,tick]
      fin_cases k <;> decide
    simp [link,tick,hj]
  change (∑ j : Low t, tick (link (.inr (i,k)) (.inl j))) +
      (∑ j : Fin t, ∑ l : Fin 3, tick (link (.inr (i,k)) (.inr (j,l)))) = _
  simp_rw [he]
  simp [link,tick,Low]
  omega

theorem forced {r b : Point t → ℕ} (ht : 2 ≤ t) (u : Low t)
    (h : Painted (graph t) r b)
    (hh : ∀ i : Fin t, ∃ k : Fin 3, r (.inr (i,k)) = r (.inl u) + 1) :
    t ≤ r (.inl u) := by
  choose k hk using hh
  have hw := fixedScore_iff.mp h
  have hl := hw.1 (.inl u)
  rw [low_row] at hl
  have tie_each (i : Fin t) : tie (graph t) b (.inl u) (.inr (i,k i)) := by
    have hi := hw.1 (.inr (i,k i))
    rw [high_row ht] at hi
    exact ⟨True.intro,by have := hk i; omega⟩
  have hle := hw.2.2.1 (.inl u)
  let v : Fin t → Point t := fun i => .inr (i,k i)
  have hv : Function.Injective v := by
    intro i j e
    simp [v] at e
    exact e.1
  have hs : (univ.image v) ⊆ univ.filter (tie (graph t) b (.inl u)) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,tie_each i⟩
  have hsize := (card_le_card hs).trans hle
  simpa [card_image_of_injective _ hv] using hsize

theorem shifted_layers {r b : Point t → ℕ} (ht : 2 ≤ t)
    (hl : ∀ u : Low t, r (.inl u) ≤ 1)
    (hh : ∀ i : Fin t, ∃ z : ℕ, z ≤ 1 ∧
      ∀ j : Fin 3, ∃ k : Fin 3, r (.inr (i,k)) = j.val + z) :
    ¬ Painted (graph t) r b := by
  intro h
  let u : Low t := ⟨0,by omega⟩
  have hu := hl u
  have he (i : Fin t) : ∃ k : Fin 3, r (.inr (i,k)) = r (.inl u) + 1 := by
    obtain ⟨z,hz,hw⟩ := hh i
    obtain ⟨k,hk⟩ := hw ⟨r (.inl u)+1-z,by omega⟩
    exact ⟨k,hk.trans (Nat.sub_add_cancel (by omega))⟩
  have := forced ht u h he
  omega

theorem uniform_shift {r b : Point t → ℕ} (ht : 2 ≤ t) {z : ℕ} (hz : z ≤ 1)
    (hl : ∀ u : Low t, r (.inl u) = z)
    (hh : ∀ i : Fin t, ∃ k : Fin 3, r (.inr (i,k)) = 1 + z) :
    ¬ Painted (graph t) r b := by
  intro h
  let u : Low t := ⟨0,by omega⟩
  have hu := hl u
  have := forced ht u h (by simpa [hu,Nat.add_comm] using hh)
  omega

#print axioms forced
#print axioms shifted_layers
#print axioms uniform_shift
end
end FixedTotals.TriangleJoin
