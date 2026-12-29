import BoxesMax
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace ShortProfile
open Finset
open scoped Classical
noncomputable section
variable {ι κ σ τ : Type}

def score [DecidableEq τ] (A : Finset σ) (l : σ → κ → τ) (r : σ → ι → τ) (i : ι) (x : κ) :=
  ∑ s ∈ A, if l s x = r s i then (1:ℝ) else 0

/-- A point and query have one key each per scale. A membership is encoded by
equality of exactly one key. Neither the key space nor its size enters the bound. -/
theorem keyed [DecidableEq τ] (S : Finset ι) (X : Finset κ) (u : ι → κ → ℝ)
    (v : κ → ℝ) (A : Finset σ) (l : σ → κ → τ) (r : σ → ι → τ)
    {E : ℝ} (hE : 0 ≤ E) (g : ∀ i ∈ S, ∑ j ∈ S, |inner X (u i) (u j)| ≤ E) :
    (∑ i ∈ S, (∑ x ∈ X, u i x * v x * score A l r i x)^2) ≤
      A.card*(A.card*(∑ x ∈ X, v x^2)*E) := by
  let T (i : ι) := A.image fun s => (s,r s i)
  let B := S.biUnion T
  let C (b : σ × τ) := X.filter fun x => l b.1 x = b.2
  have hp : ∀ i ∈ S, T i ⊆ B := fun i hi x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  have hc : ∀ i ∈ S, (T i).card ≤ A.card := fun _ _ => card_image_le
  have hl (x : κ) (_hx : x ∈ X) : load B C x ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro b hb
      obtain ⟨i,_,ht⟩ := mem_biUnion.mp (mem_filter.mp hb).1
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      exact hs
    intro b hb d hd h
    have e := (mem_filter.mp (mem_filter.mp hb).2).2
    have f := (mem_filter.mp (mem_filter.mp hd).2).2
    exact Prod.ext h (e.symm.trans ((congrArg (fun s => l s x) h).trans f))
  apply le_trans _ (maximal S X u v B C T hE g hp hc hl)
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  congr 1
  dsimp only [T]
  rw [sum_image (by intro a _ b _ he;exact congrArg Prod.fst he)]
  simp only [score,mul_sum,inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro x hx
  simp [cut,C,hx,mul_ite]

#print axioms keyed
end
end ShortProfile
