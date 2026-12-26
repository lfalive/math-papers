import HorizontalStack
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- Any finite planar point set admits a linear coordinate x+t*y that
is injective on the set. -/
theorem finite_planar_linear_injective (P:Finset (ℝ×ℝ)) :
    ∃ t:ℝ,Set.InjOn (fun p:ℝ×ℝ=>p.1+t*p.2) (P:Set (ℝ×ℝ)) := by
  classical
  let bad:=(P.product P).image (fun z=>(z.2.1-z.1.1)/(z.1.2-z.2.2))
  let B:=insert (0:ℝ) bad
  have hB:B.Nonempty:=⟨0,mem_insert_self _ _⟩
  let t:=B.max' hB+1
  refine ⟨t,?_⟩
  intro x hx y hy he
  change x.1+t*x.2=y.1+t*y.2 at he
  by_cases hxy:x.2=y.2
  · exact Prod.ext (by rw [hxy] at he;linarith) hxy
  · exfalso
    have hb:(y.1-x.1)/(x.2-y.2)∈B:=mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    have heq:t=(y.1-x.1)/(x.2-y.2):=by apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr;nlinarith only [he]
    have H:=le_max' B _ hb
    dsimp [t] at heq
    linarith

/-- An odd intermediate level set yields an actual scalar 3D projection
of the stack. The adapted coordinates may be arbitrary linear maps. -/
theorem odd_stack_from_adapted_levels (P:Finset (ℝ×ℝ)) (K:Finset ℝ)
    (a b c d r:ℝ) (hr:0<r)
    (hOdd:Odd (((P.product K).image (fun z=>(c*z.1.1+d*z.1.2,a*z.1.1+b*z.1.2+r*z.2))).card)) :
    let S:=(P.product K).image (fun z=> (!₂[z.1.1,z.1.2,z.2] : P3))
    ∃ u:P3,u≠0 ∧ Odd (S.image (fun p=>inner ℝ p u)).card := by
  classical
  let L:=(P.product K).image (fun z=>(a*z.1.1+b*z.1.2+r*z.2,c*z.1.1+d*z.1.2))
  have he : L=(((P.product K).image (fun z=>(c*z.1.1+d*z.1.2,a*z.1.1+b*z.1.2+r*z.2))).image Prod.swap) := by
    rw [image_image];rfl
  have hL:Odd L.card:=by rw [he,card_image_of_injective _ Prod.swap_injective];exact hOdd
  obtain ⟨t,ht⟩:=finite_planar_linear_injective L
  let u:P3:=!₂[a+t*c,b+t*d,r]
  have hu:u≠0:=by
    intro H
    have H':=congrArg (fun v:P3=>v 2) H
    simp [u] at H';linarith
  refine ⟨u,hu,?_⟩
  have hinner (z:(ℝ×ℝ)×ℝ) : inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u=
      (a*z.1.1+b*z.1.2+r*z.2)+t*(c*z.1.1+d*z.1.2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,dotProduct,Fin.sum_univ_three]
    ring
  rw [image_image]
  have hF : (fun z:(ℝ×ℝ)×ℝ=>inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u)=
      (fun z=>(a*z.1.1+b*z.1.2+r*z.2)+t*(c*z.1.1+d*z.1.2)) := funext hinner
  simp only [Function.comp_def,hF]
  have hIm : (P.product K).image (fun z=>(a*z.1.1+b*z.1.2+r*z.2)+t*(c*z.1.1+d*z.1.2)) = L.image (fun p=>p.1+t*p.2) := by rw [image_image];rfl
  rw [hIm,card_image_of_injOn ht];exact hL

#print axioms finite_planar_linear_injective
#print axioms odd_stack_from_adapted_levels
end
end OddProjectionResearch
