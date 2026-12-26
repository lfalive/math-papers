import Divisible
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

variable {A B : Finset ℝ}

/-- Every finite family of differences has a longest one. Break ties
by the displacement in the original reals. The midpoint inequality
alone implies this displacement has exactly one representation. -/
theorem widest (w : ℝ → ℝ) (hmid : ∀ d z, 2*w d ≤ w (d+z)+w (d-z))
    (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, (∀ x ∈ A, ∀ y ∈ B, w (y-x) ≤ w (b-a)) ∧
      (∀ x ∈ A, ∀ y ∈ B, w (y-x) = w (b-a) → y-x ≤ b-a) ∧
      (∀ x ∈ A, ∀ y ∈ B, y-x=b-a → x=a ∧ y=b) := by
  let v := fun p : Point => w (p.2-p.1)
  obtain ⟨p,hp,hm⟩ := exists_max_image (A.product B) v (ha.product hb)
  let R := (A.product B).filter fun q => v q=v p
  have hr : R.Nonempty := ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨⟨a,b⟩,hab,ht⟩ := exists_max_image R (fun q => q.2-q.1) hr
  obtain ⟨hab,he⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  change w (b-a)=v p at he
  have h1 (x) (hx : x ∈ A) (y) (hy : y ∈ B) : w (y-x) ≤ w (b-a) := by
    rw [he];exact hm (x,y) (mem_product.mpr ⟨hx,hy⟩)
  have h2 (x) (hx : x ∈ A) (y) (hy : y ∈ B) (e : w (y-x)=w (b-a)) : y-x ≤ b-a :=
    ht (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e.trans he⟩)
  refine ⟨a,ha,b,hb,h1,h2,?_⟩
  intro x hx y hy eq
  have hc := hmid (b-a) (x-a)
  rw [show b-a+(x-a)=y-a by linarith,show b-a-(x-a)=b-x by ring] at hc
  have hv := h2 a ha y hy (by linarith [h1 a ha y hy,h1 x hx b hb])
  have ht' := h2 x hx b hb (by linarith [h1 a ha y hy,h1 x hx b hb])
  constructor <;> linarith

lemma complex_midpoint (f : ℝ →+ ℂ) (d z : ℝ) :
    2*‖f d‖ ≤ ‖f (d+z)‖ + ‖f (d-z)‖ := by
  have h := norm_add_le (f (d+z)) (f (d-z))
  rw [←map_add,show d+z+(d-z)=d+d by ring,map_add,←two_mul,norm_mul,Complex.norm_two] at h
  exact h

lemma diameter (f : ℝ →+ ℂ) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hne : f (y-x) ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ A, 0 < ‖f (b-a)‖ ∧
      (∀ x ∈ A, ∀ y ∈ A, ‖f (y-x)‖ ≤ ‖f (b-a)‖) ∧
      (∀ x ∈ A, ∀ y ∈ A, ‖f (y-x)‖ = ‖f (b-a)‖ → |y-x| ≤ |b-a|) ∧
      (∀ x ∈ A, ∀ y ∈ A, y-x=b-a → x=a ∧ y=b) := by
  obtain ⟨a,ha,b,hb,hmax,ht,hu⟩ := widest (fun d => ‖f d‖) (complex_midpoint f)
    (show A.Nonempty from ⟨_,hx⟩) (show A.Nonempty from ⟨_,hy⟩)
  refine ⟨a,ha,b,hb,lt_of_lt_of_le (norm_pos_iff.mpr hne) (hmax x hx y hy),hmax,?_,hu⟩
  intro u hu v hv he
  have h1 := ht u hu v hv he
  have h2 := ht v hv u hu (by rw [←neg_sub v u,map_neg,norm_neg];exact he)
  exact le_trans (abs_le.mpr ⟨by linarith,h1⟩) (le_abs_self _)

#print axioms widest
#print axioms complex_midpoint
#print axioms diameter
end
end StackPencil
