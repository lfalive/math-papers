import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Scalar contacts at two opposite vertical coefficients. -/

namespace OppositeTilts
open Finset
open scoped Classical
noncomputable section

lemma consecutive {a b : ℕ} (h : a + 1 = b) : Odd a ∨ Odd b := by
  by_cases he : a % 2 = 1
  · exact Or.inl ⟨a / 2, by omega⟩
  · exact Or.inr ⟨a / 2, by omega⟩

/-- U meets B only at its maximum M and misses C. P permits the
    removal of a symmetric subset before looking for this contact. -/
theorem contrast (U P B C : Finset ℝ) (M : ℝ)
    (hp : Disjoint U P) (hm : M ∈ U) (hu : ∀ x ∈ U, x ≤ M)
    (hl : ∀ x ∈ U, -M < x) (hb : M ∈ B) (hy : ∀ y ∈ B, M ≤ y)
    (hc : ∀ y ∈ C, y ≤ -M) (same : (P ∪ B).card = (P ∪ C).card) :
    (U ∪ P ∪ B).card + 1 = (U ∪ P ∪ C).card := by
  have left : U ∩ (P ∪ B) = {M} := by
    ext x
    simp only [mem_inter,mem_union,mem_singleton]
    constructor
    · rintro ⟨hx,hx'|hx'⟩
      · exact (disjoint_left.mp hp hx hx').elim
      · exact le_antisymm (hu x hx) (hy x hx')
    · rintro rfl
      exact ⟨hm,Or.inr hb⟩
  have right : Disjoint U (P ∪ C) := by
    refine disjoint_left.mpr fun x hx h => ?_
    rcases mem_union.mp h with h1|h1
    · exact disjoint_left.mp hp hx h1
    · exact (hl x hx).not_ge (hc x h1)
  rw [union_assoc,union_assoc,card_union_of_disjoint right,← same]
  have h := card_union_add_card_inter U (P ∪ B)
  rwa [left,card_singleton] at h

/-- The four-layer application with a positive excess of the
    extreme projected value over the magnitude of the other end. -/
theorem offPlane (A B : Finset ℝ) (M E a : ℝ) (ha : 0 < a)
    (hm : M ∈ A) (hu : ∀ x ∈ A, x ≤ M) (hl : ∀ x ∈ A, -M < x)
    (he : 0 < E) (hb : -E ∈ B) (hy : ∀ y ∈ B, -E ≤ y ∧ y ≤ E)
    (hw : M < a * E) :
    let t := (M+E)/(1+a)
    let f := fun s : ℝ => A ∪ (B ∪ {-t,t}).image (fun y => y + s)
    (f ((1+a)*t)).card + 1 = (f (-((1+a)*t))).card := by
  intro t f
  have h : 0 < 1+a := add_pos zero_lt_one ha
  have hp : 0 < M := by linarith [hl M hm]
  have ht : 0 < t := div_pos (add_pos hp he) h
  have hte : t < E := (div_lt_iff₀ h).mpr (by linarith)
  have eq : (1+a)*t = M+E := mul_div_cancel₀ _ h.ne'
  let L := B ∪ {-t,t}
  have hL : ∀ y ∈ L, -E ≤ y ∧ y ≤ E := by
    intro y h'
    rcases mem_union.mp h' with hy'|hy'
    · exact hy y hy'
    · simp only [mem_insert,mem_singleton] at hy'
      rcases hy' with h1|h1 <;> constructor <;> linarith
  have c (s : ℝ) : (L.image (fun y => y+s)).card = L.card :=
    card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  have h1 : M ∈ L.image (fun y => y+(1+a)*t) :=
    mem_image.mpr ⟨-E,mem_union_left _ hb,by linarith⟩
  have h2 : ∀ y ∈ L.image (fun x => x+(1+a)*t), M ≤ y := by
    intro y h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
    linarith [(hL x hx).1]
  have h3 : ∀ y ∈ L.image (fun x => x + -((1+a)*t)), y ≤ -M := by
    intro y h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
    linarith [(hL x hx).2]
  have hr := contrast A ∅ _ _ M (by simp) hm hu hl h1 h2 h3 (by simp only [empty_union,c])
  simpa only [union_empty] using hr

end
end OppositeTilts

#print axioms OppositeTilts.contrast
#print axioms OppositeTilts.offPlane
