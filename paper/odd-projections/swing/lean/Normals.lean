import Axes
import TwoTools
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace PlanePair



variable {S : Finset P3} {u v : P3} {a b : ℝ}

def success (S : Finset P3) : Prop := ∃ u : P3, u ≠ 0 ∧ Odd (S.image (fun p => inner ℝ p u)).card

lemma shifted (S : Finset P3) (u : P3) (a : ℝ) :
    (S.image (fun p => inner ℝ p u - a)).card = (S.image (fun p => inner ℝ p u)).card := by
  have h := card_image_of_injective (S.image (fun p => inner ℝ p u))
    (f := fun t => t-a) (fun _ _ e => sub_left_inj.mp e)
  rw [image_image] at h
  exact h

lemma one (hs : S.Nonempty) (hu : u ≠ 0) (h : ∀ p ∈ S, inner ℝ p u = a) :
    success S := by
  have e : S.image (fun p => inner ℝ p u) = {a} := by
    ext x
    simp only [mem_image,mem_singleton]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact h p hp
    · rintro rfl
      obtain ⟨p,hp⟩ := hs
      exact ⟨_,hp,h p hp⟩
  exact ⟨u,hu,by rw [e,card_singleton];decide⟩

theorem crossing (hs : S.Nonempty) (hu : u ≠ 0) (hv : v ≠ 0)
    (ind : ∀ t : ℝ, u + t • v ≠ 0)
    (h : ∀ p ∈ S, inner ℝ p u = a ∨ inner ℝ p v = b) : success S := by
  classical
  by_contra hn
  have hx : 0 ∈ S.image (fun p => inner ℝ p u - a) := by
    by_contra hm
    refine hn (one hs hv (a := b) (fun p hp => (h p hp).resolve_left (fun e => ?_)))
    exact hm (mem_image.mpr ⟨_,hp,sub_eq_zero.mpr e⟩)
  have hy : 0 ∈ S.image (fun p => inner ℝ p v - b) := by
    by_contra hm
    refine hn (one hs hu (a := a) (fun p hp => (h p hp).resolve_right (fun e => ?_)))
    exact hm (mem_image.mpr ⟨_,hp,sub_eq_zero.mpr e⟩)
  have he (z : P3) (hz : z ≠ 0) (r : ℝ) : ¬Odd (S.image (fun p => inner ℝ p z - r)).card := by
    rw [shifted]
    exact fun ho => hn ⟨_,hz,ho⟩
  obtain ⟨t,_,ht⟩ := axes S _ _ (fun p hp =>
    (h p hp).imp sub_eq_zero.mpr sub_eq_zero.mpr) hx hy (he _ hu _) (he _ hv _)
  have eq : (fun p => inner ℝ p u - a + t*(inner ℝ p v - b)) =
      fun p => inner ℝ p (u+t • v) - (a+t*b) := by
    ext p
    rw [inner_add_right,inner_smul_right]
    ring
  rw [eq] at ht
  exact he _ (ind t) _ ht

#print axioms crossing
end PlanePair
end
end OddProjectionResearch
