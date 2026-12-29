import DigitPlay
open Finset
open scoped Classical
noncomputable section
namespace GridCore
variable {α β ι : Type} (V : Finset β) (P : Finset α) (f : α → Bool → β)
  (side : β → Bool)

def across (D : Finset β) (v : β) := D.filter fun w => side w ≠ side v

theorem loss_bound (hi : Function.Injective (ends f))
    (hs : ∀ p b, side (f p b) = b) (D : Finset β) (v : β) :
    degree P f v ≤ (choices P f D v).card + (across side D v).card := by
  let b := side v
  let A := (choices P f ∅ v).filter fun p => f p (!b) ∈ D
  have hex (p) (hp : p ∈ choices P f ∅ v) : f p b = v := by
    obtain ⟨_,a,he,_⟩ := mem_filter.mp hp
    have ha : b = a := by rw [show b = side v from rfl,← he,hs]
    exact ha.symm ▸ he
  have hsub : choices P f ∅ v ⊆ choices P f D v ∪ A := by
    intro p hp
    rw [mem_union]
    by_cases h : f p (!b) ∈ D
    · exact Or.inr (mem_filter.mpr ⟨hp,h⟩)
    exact Or.inl (mem_filter.mpr ⟨(mem_filter.mp hp).1,b,hex p hp,h⟩)
  have hA : A.card ≤ (across side D v).card := by
    apply card_le_card_of_injOn (fun p => f p (!b))
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).2,by rw [hs];simp [b]⟩
    intro p hp q hq he
    have h : f p b = f q b :=
      (hex p (mem_filter.mp hp).1).trans (hex q (mem_filter.mp hq).1).symm
    apply hi
    rw [ends,ends]
    cases hb : b <;> rw [hb] at h he <;> simp_all only [Bool.not_false,Bool.not_true]
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hA _))

theorem family (C : Finset ι) (A : ι → Finset α) (hi : Function.Injective (ends f))
    (hs : ∀ p b, side (f p b) = b) (hc : ∀ i ∈ C, covers V (A i) f)
    (D : Finset β) (t : ℕ) (hd : D.card < V.card)
    (hg : ∀ i ∈ C, ∀ v ∈ V, v ∉ D →
      t + (across side D v).card < degree (A i) f v) :
    (∀ i ∈ C, (live (A i) f D).Nonempty) ∧
    (∀ i ∈ C, ∀ j ∈ C, stable (live (A i) f D) (live (A j) f D) f t) := by
  have h (i) (hi' : i ∈ C) (v) (hv : v ∈ V) (hn : v ∉ D) :
      t < (choices (A i) f D v).card := by
    have hu := loss_bound (A i) f side hi hs D v
    have hl := hg i hi' v hv hn
    omega
  refine ⟨fun i h' => active V (A i) f hd (h i h'),?_⟩
  intro i h₁ j h₂
  apply sufficient V _ _ _ (hc i h₁) _ (h j h₂)
  intro x y a b he
  rw [← hs x a,he,hs]

#print axioms loss_bound
#print axioms family
end GridCore
