import ParallelDisplacements
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- Two translates of a nonempty finite real level set, separated by
its width, meet in exactly one level. The union has odd cardinality. -/
theorem oddWidthUnion (A : Finset ℝ) (hA : A.Nonempty) :
    let w:=A.max' hA-A.min' hA
    Odd (A∪A.image (fun x=>x+w)).card := by
  classical
  let lo:=A.min' hA
  let hi:=A.max' hA
  let w:=hi-lo
  let B:=A.image (fun x=>x+w)
  have hhi : hi∈A:=max'_mem A hA
  have hlo : lo∈A:=min'_mem A hA
  have hab : A∩B={hi} := by
    ext x
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨y,hy',he⟩:=mem_image.mp hy
      have h1:=min'_le A y hy'
      have h2:=le_max' A x hx
      change y+(hi-lo)=x at he
      linarith
    · rintro rfl
      exact ⟨hhi,mem_image.mpr ⟨lo,hlo,by change lo+(hi-lo)=hi;ring⟩⟩
  have hcard : B.card=A.card := card_image_of_injective A (fun x y h=>add_right_cancel h)
  have h:=card_union_add_card_inter A B
  rw [hab,card_singleton,hcard] at h
  change Odd (A∪B).card
  exact ⟨A.card-1,by have hp:=card_pos.mpr hA;omega⟩

/-- Every prism-like set which is the union of two identical finite
configurations on distinct horizontal planes has an odd projection.
The planar seed may be arbitrary, including a planar all-even set. -/
theorem oddProjectionTwoLayers (P : Finset (ℝ×ℝ)) (hp : P.Nonempty) (h : ℝ) (hh : h≠0) :
    let base (x : ℝ×ℝ) : P3 := !₂[x.1,x.2,0]
    let top (x : ℝ×ℝ) : P3 := !₂[x.1,x.2,h]
    let S := P.image base ∪ P.image top
    ∃ u : P3,u≠0 ∧ Odd (S.image (fun p=>inner ℝ p u)).card := by
  classical
  dsimp only
  let A:=P.image Prod.fst
  have hA:A.Nonempty:=hp.image _
  let w:=A.max' hA-A.min' hA
  let u : P3 := !₂[1,0,w/h]
  have hu : u≠0 := by
    intro he
    have H:=congrArg (fun v : P3=>v 0) he
    norm_num [u] at H
  refine ⟨u,hu,?_⟩
  have hbase (x : ℝ×ℝ) : inner ℝ (!₂[x.1,x.2,0] : P3) u=x.1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,dotProduct,Fin.sum_univ_three]
  have htop (x : ℝ×ℝ) : inner ℝ (!₂[x.1,x.2,h] : P3) u=x.1+w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,dotProduct,Fin.sum_univ_three,div_mul_cancel₀ w hh]
  rw [image_union,image_image,image_image]
  have h1 : (fun x : ℝ×ℝ=>inner ℝ (!₂[x.1,x.2,0] : P3) u)=Prod.fst := funext hbase
  have h2 : (fun x : ℝ×ℝ=>inner ℝ (!₂[x.1,x.2,h] : P3) u)=(fun x=>x.1+w) := funext htop
  simp only [Function.comp_def,h1,h2]
  have he : P.image (fun x : ℝ×ℝ=>x.1+w)=A.image (fun x=>x+w) := by simp [A,image_image,Function.comp_def]
  rw [he]
  exact oddWidthUnion A hA

#print axioms oddWidthUnion
#print axioms oddProjectionTwoLayers
end
end OddProjectionResearch
