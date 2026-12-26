import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000

theorem multiHall {W R : Type*} [Fintype W] [DecidableEq R] (L : W → Finset R) (b : W → ℕ)
    (hb : ∀ s : Finset W, ∑ i ∈ s, b i ≤ (s.biUnion L).card) :
    ∃ g : W → Finset R, (∀ i, g i ⊆ L i) ∧ (∀ i, (g i).card = b i) ∧
      ∀ i j, i ≠ j → Disjoint (g i) (g j) := by
  let M := fun i : Σ w : W, Fin (b w) => L i.1
  have hh : ∀ t, (t : Finset (Σ w : W, Fin (b w))).card ≤ (t.biUnion M).card := by
    intro t
    let s := t.image Sigma.fst
    have hs : t ⊆ s.sigma (fun i => (univ : Finset (Fin (b i)))) := by
      intro x hx
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    apply (card_le_card hs).trans
    rw [card_sigma]
    simp only [card_univ,Fintype.card_fin]
    apply (hb s).trans
    apply card_le_card
    intro x hx
    obtain ⟨y,hy,hyx⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨z,hz,hyx⟩
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' M).mp hh
  refine ⟨fun i => univ.image (fun x : Fin (b i) => f ⟨i,x⟩),?_,?_,?_⟩
  · intro i x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact hm ⟨i,y⟩
  · intro i
    have hi : Function.Injective (fun x : Fin (b i) => f ⟨i,x⟩) := by
      intro x y h
      simpa using hf h
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,he⟩ := mem_image.mp hy
    exact hij (congrArg Sigma.fst (hf he.symm))

#print axioms multiHall

end
end FixedTotals
