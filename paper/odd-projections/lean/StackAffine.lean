import AxisBox
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- A nonsingular affine change in the base preserves existence of an odd
scalar projection, including projections parallel to the base. -/
theorem stack_affine (P : Finset Plane) (K : Finset ℝ) (A B C D e f : ℝ)
    (hdet : A*D-B*C ≠ 0)
    (ho : StackOdd (P.image fun p => (A*p.1+B*p.2+e,C*p.1+D*p.2+f)) K) :
    StackOdd P K := by
  classical
  obtain ⟨u,hu,ho⟩ := ho
  let v : P3 := !₂[A*u 0 + C*u 1,B*u 0 + D*u 1,u 2]
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrArg (fun w : P3 => w 0) h
    have h2 := congrArg (fun w : P3 => w 1) h
    have h3 := congrArg (fun w : P3 => w 2) h
    simp [v] at h1 h2 h3
    apply hu
    ext i
    fin_cases i
    · change u 0 = 0
      apply mul_left_cancel₀ hdet
      rw [mul_zero]
      linear_combination D*h1-C*h2
    · change u 1 = 0
      apply mul_left_cancel₀ hdet
      rw [mul_zero]
      linear_combination A*h2-B*h1
    · exact h3
  let g (p : Plane) := (A*p.1+B*p.2+e,C*p.1+D*p.2+f)
  let G (z : StackPoint) := (g z.1,z.2)
  let L (w : P3) (z : StackPoint) := inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) w
  let T (x : ℝ) := x + (e*u 0+f*u 1)
  have him : (P.image g).product K = (P.product K).image G := by
    ext ⟨p,k⟩
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := mem_product.mp h
      obtain ⟨q,hq,hq'⟩ := mem_image.mp h1
      exact mem_image.mpr ⟨(q,k),mem_product.mpr ⟨hq,h2⟩,Prod.ext hq' rfl⟩
    · intro h
      obtain ⟨⟨q,j⟩,hz,he⟩ := mem_image.mp h
      rw [←he]
      exact mem_product.mpr ⟨mem_image_of_mem g (mem_product.mp hz).1,(mem_product.mp hz).2⟩
  have heq : L u ∘ G = T ∘ L v := by
    funext z
    simp [L,G,g,T,EuclideanSpace.inner_eq_star_dotProduct,v,dotProduct,Fin.sum_univ_three]
    ring
  refine ⟨v,hv,?_⟩
  rw [image_image] at ho ⊢
  change Odd (((P.image g).product K).image (L u)).card at ho
  have hin : Function.Injective T := fun _ _ h => add_right_cancel h
  rw [him,image_image,heq,←image_image,card_image_of_injective _ hin] at ho
  exact ho

theorem stack_linear (P : Finset Plane) (K : Finset ℝ) (A B C D : ℝ)
    (hdet : A*D-B*C ≠ 0) (ho : StackOdd (baseChange P A B C D) K) :
    StackOdd P K := by
  apply stack_affine P K A B C D 0 0 hdet
  simpa only [baseChange,add_zero] using ho

#print axioms stack_affine
#print axioms stack_linear
end
end OddProjectionResearch
