import AxisNormalization
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- There are two distinct directions in the plane such that every
line containing at least three base points is parallel to one of them.
Directions are specified by their normals. -/
def TwoDirections (P : Finset Plane) : Prop :=
  ∃ A B C D : ℝ, A*D-B*C ≠ 0 ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
      x ≠ y → x ≠ z → y ≠ z → area x y z = 0 →
      rowMap A B x = rowMap A B y ∨ rowMap C D x = rowMap C D y

/-- Arbitrary real heights, and arbitrarily many points on each rich line. -/
theorem oddProjectionTwoDirections (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : K.Nonempty) (h : TwoDirections P) : StackOdd P K := by
  classical
  obtain ⟨A,B,C,D,hdet,ht⟩ := h
  let g (p : Plane) := (rowMap A B p,rowMap C D p)
  apply stack_linear P K A B C D hdet
  apply stack_axis_triples _ K (hp.image g) hk
  intro a b t ha hb
  let L := rowMap (a*A+b*C) (a*B+b*D)
  have hn : (a*A+b*C ≠ 0 ∨ a*B+b*D ≠ 0) := by
    by_contra! hn
    apply mul_ne_zero ha hdet
    linear_combination D*hn.1-C*hn.2
  have hl (p : Plane) : L p = a*(g p).1+b*(g p).2 := by
    dsimp [g,L,rowMap];ring
  change ((P.image g).filter fun p => a*p.1+b*p.2=t).card ≤ 2
  by_contra! hcard
  obtain ⟨x',hx',y',hy',z',hz',hxy,hxz,hyz⟩ := two_lt_card.mp hcard
  obtain ⟨hx',ex⟩ := mem_filter.mp hx'
  obtain ⟨hy',ey⟩ := mem_filter.mp hy'
  obtain ⟨hz',ez⟩ := mem_filter.mp hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hx'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hy'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
  have har : area x y z = 0 := area_zero_of_row hn
    (show L x=L y by rw [hl,hl,ex,ey]) (show L x=L z by rw [hl,hl,ex,ez])
  have hxy' := ht x hx y hy z hz (fun e => hxy (congrArg g e)) (fun e => hxz (congrArg g e))
    (fun e => hyz (congrArg g e)) har
  apply hxy
  rcases hxy' with e|e
  · change (g x).1 = (g y).1 at e
    apply Prod.ext e
    apply mul_left_cancel₀ hb
    rw [e] at ex
    linarith only [ex,ey]
  · change (g x).2 = (g y).2 at e
    apply Prod.ext _ e
    apply mul_left_cancel₀ ha
    rw [e] at ex
    linarith only [ex,ey]

/-- The original set/image/ncard conclusion under the prism hypothesis. -/
theorem oddProjectionTwoDirectionsSet (S : Set P3) (hne : S.Nonempty)
    (P : Finset Plane) (K : Finset ℝ)
    (hs : S = (fun z : StackPoint => (!₂[z.1.1,z.1.2,z.2] : P3)) '' (↑(P.product K)))
    (h : TwoDirections P) :
    ∃ u : P3, u ≠ 0 ∧ Odd ((Set.image (fun p => inner ℝ p u) S).ncard) := by
  classical
  subst S
  obtain ⟨_,⟨z,hz,_⟩⟩ := hne
  obtain ⟨hp,hk⟩ := mem_product.mp (show z ∈ P.product K from hz)
  obtain ⟨u,hu,ho⟩ := oddProjectionTwoDirections P K ⟨_,hp⟩ ⟨_,hk⟩ h
  refine ⟨u,hu,?_⟩
  have he :
      (((P.product K).image fun x => (!₂[x.1.1,x.1.2,x.2] : P3)).image
        (fun p => inner ℝ p u) : Set ℝ) =
      Set.image (fun p => inner ℝ p u)
        ((fun x : StackPoint => (!₂[x.1.1,x.1.2,x.2] : P3)) '' (↑(P.product K))) := by simp
  rw [←he,Set.ncard_coe_finset]
  exact ho

#print axioms oddProjectionTwoDirections
#print axioms oddProjectionTwoDirectionsSet
end
end OddProjectionResearch
