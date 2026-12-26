import StackRead
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

def stack (P : Finset Plane) (K : Finset ℝ) : Finset Space :=
  (P ×ˢ K).image fun z => (!₂[z.1.1,z.1.2,z.2] : Space)

lemma scalar (P : Finset Plane) (K : Finset ℝ) (a b r : ℝ) :
    (stack P K).image (fun p => inner ℝ p (!₂[a,b,r] : Space)) =
      ((P.image (read a b)) ×ˢ K).image (project r) := by
  have h (z : Plane × ℝ) :
      inner ℝ (!₂[z.1.1,z.1.2,z.2] : Space) (!₂[a,b,r] : Space) = project r (read a b z.1,z.2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,Fin.sum_univ_three,project,read]
  rw [stack,image_image]
  ext x
  simp only [mem_image,Function.comp_apply,h]
  constructor
  · rintro ⟨⟨p,k⟩,hpk,rfl⟩
    obtain ⟨hp,hk⟩ := mem_product.mp hpk
    exact ⟨(read a b p,k),mem_product.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,hk⟩,rfl⟩
  rintro ⟨⟨y,k⟩,hyk,rfl⟩
  obtain ⟨hy,hk⟩ := mem_product.mp hyk
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact ⟨(p,k),mem_product.mpr ⟨hp,hk⟩,rfl⟩

theorem odd_stack {P : Finset Plane} {K : Finset ℝ} {d c : ℝ}
    (hP : P.Nonempty) (hK : K.Nonempty) (h : Pulse K d c) :
    ∃ u : Space, u ≠ 0 ∧ Odd ((stack P K).image (fun p => inner ℝ p u)).card := by
  obtain ⟨a,b,r,hab,ho⟩ := read_pulse hP hK h
  refine ⟨!₂[a,b,r],?_,by rw [scalar];exact ho⟩
  intro he
  rcases hab with ha|hb
  · exact ha (congrArg (fun x : Space => x 0) he)
  exact hb (congrArg (fun x : Space => x 1) he)

theorem odd_stack_set {P : Finset Plane} {K : Finset ℝ} {d c : ℝ}
    (hP : P.Nonempty) (hK : K.Nonempty) (h : Pulse K d c) :
    ∃ u : Space, u ≠ 0 ∧ Odd (Set.image (fun p => inner ℝ p u) (stack P K : Set Space)).ncard := by
  obtain ⟨u,hne,ho⟩ := odd_stack hP hK h
  refine ⟨u,hne,?_⟩
  rw [← Finset.coe_image,Set.ncard_coe_finset]
  exact ho

#print axioms odd_stack
#print axioms odd_stack_set
end
end StackWindows
