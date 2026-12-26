import StepParity
import PulseSpace
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace

def OddPlaneCount (P : Finset Plane) (K : Finset ℝ) : Prop :=
  ∃ u : Space, u ≠ 0 ∧ Odd (Set.image (fun p => inner ℝ p u) (stack P K : Set Space)).ncard

variable {P : Finset Plane} {K : Finset ℝ} {s d : ℝ}

theorem vertical (hP : P.Nonempty) (h : Odd K.card) : OddPlaneCount P K := by
  have hi : (stack P K).image (fun p => inner ℝ p (!₂[0,0,1] : Space)) = K := by
    rw [scalar]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨z,k⟩,hzk,rfl⟩ := mem_image.mp hx
      obtain ⟨hz,hk⟩ := mem_product.mp hzk
      obtain ⟨p,_,rfl⟩ := mem_image.mp hz
      simpa [read,project] using hk
    intro hx
    obtain ⟨p,hp⟩ := hP
    exact mem_image.mpr ⟨(read 0 0 p,x),mem_product.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,hx⟩,
      by simp [read,project]⟩
  refine ⟨!₂[0,0,1],fun he => one_ne_zero (α:=ℝ) (congrArg (fun x : Space => x 2) he),?_⟩
  rwa [← Finset.coe_image,Set.ncard_coe_finset,hi]

theorem one_odd_step (hP : P.Nonempty) (hs : 0 < s)
    (hmin : ∀ x ∈ K, ∀ y ∈ K, x < y → s ≤ y-x)
    (hd : 0 < d) (h2 : d ≤ 2*s) (ho : Odd (steps K d).card) :
    OddPlaneCount P K := by
  obtain ⟨z,hz⟩ := some_pulse hs hmin hd h2 ho
  obtain ⟨x,hx,_⟩ := step_present K ho
  exact odd_stack_set hP ⟨x,hx⟩ hz

theorem long_even_stack (hP : P.Nonempty) (hk : K.Nonempty)
    (hs : 0 < s) (hmin : ∀ x ∈ K, ∀ y ∈ K, x < y → s ≤ y-x)
    (hhigh : ∀ d, 2*s < d → Even (steps K d).card) :
    OddPlaneCount P K := by
  rcases Nat.even_or_odd K.card with he|ho
  · obtain ⟨z,hz⟩ := no_large_odd hk he hs hmin hhigh
    exact odd_stack_set hP hk hz
  exact vertical hP ho

theorem dense_stack (hP : P.Nonempty) (hk : K.Nonempty)
    (hs : 0 < s) (hmin : ∀ x ∈ K, ∀ y ∈ K, x < y → s ≤ y-x)
    (hd : DenseHeights K s) :
    ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧
      Odd (Set.image (fun p => inner ℝ p u) (stack P K : Set Space)).ncard :=
  long_even_stack hP hk hs hmin (dense_even hd hs)

#print axioms vertical
#print axioms one_odd_step
#print axioms long_even_stack
#print axioms dense_stack
end
end StackWindows
