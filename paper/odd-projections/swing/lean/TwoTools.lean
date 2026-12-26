import FiniteOrderedLayerCount
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- A nonzero direction orthogonal to any two prescribed vectors in 3D. -/
theorem commonOrthogonal3 (a b : P3) : ∃ u : P3,u≠0 ∧ inner ℝ a u=0 ∧ inner ℝ b u=0 := by
  classical
  let s : Finset P3 := {a,b}
  let W := Submodule.span ℝ (s : Set P3)
  have hW : Module.finrank ℝ W≤2 := by
    have h := finrank_span_finset_le_card (R:=ℝ) s
    have h2 : s.card≤2 := by dsimp [s];exact (card_insert_le _ _).trans (by simp)
    exact h.trans h2
  have hsum := W.finrank_add_finrank_orthogonal
  have hd : Module.finrank ℝ P3=3 := by simp [P3]
  have hne : Wᗮ ≠ ⊥ := by
    intro H
    rw [H,finrank_bot,hd] at hsum
    omega
  obtain ⟨u,hu,hun⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha : a∈W := Submodule.subset_span (by simp [s])
  have hb : b∈W := Submodule.subset_span (by simp [s])
  exact ⟨u,hun,W.inner_right_of_mem_orthogonal ha hu,W.inner_right_of_mem_orthogonal hb hu⟩


theorem oddOffsetUnion (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ w : ℝ, Odd (A ∪ B.image (fun x => x+w)).card := by
  classical
  let hi := A.max' hA
  let lo := B.min' hB
  let w := hi-lo
  have hcard (t : ℝ) : (B.image (fun x=>x+t)).card=B.card :=
    card_image_of_injective B (fun x y h=>add_right_cancel h)
  by_cases H : Odd (A.card+B.card)
  · refine ⟨w+1,?_⟩
    have hd : Disjoint A (B.image (fun x=>x+(w+1))) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨y,hy,he⟩:=mem_image.mp hy
      have h1:=min'_le B y hy
      have h2:=le_max' A x hx
      change y+(w+1)=x at he
      dsimp [w,hi,lo] at he
      linarith
    rw [card_union_of_disjoint hd,hcard]
    exact H
  · refine ⟨w,?_⟩
    have hab : A ∩ B.image (fun x=>x+w) = {hi} := by
      ext x
      rw [mem_inter,mem_singleton]
      constructor
      · rintro ⟨hx,hy⟩
        obtain ⟨y,hy,he⟩:=mem_image.mp hy
        have h1:=min'_le B y hy
        have h2:=le_max' A x hx
        change y+w=x at he
        dsimp [w,hi,lo] at he
        exact le_antisymm h2 (by dsimp [hi];linarith)
      · rintro rfl
        exact ⟨max'_mem A hA,mem_image.mpr ⟨lo,min'_mem B hB,by dsimp [w];ring⟩⟩
    have h:=card_union_add_card_inter A (B.image (fun x=>x+w))
    rw [hab,card_singleton,hcard] at h
    rw [Nat.not_odd_iff_even] at H
    obtain ⟨k,hk⟩:=H
    exact ⟨k-1,by have H1:=card_pos.mpr hA;have H2:=card_pos.mpr hB;omega⟩



#print axioms commonOrthogonal3
#print axioms oddOffsetUnion
end
end OddProjectionResearch
