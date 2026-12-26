import Normals
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace PlanePair



variable {S : Finset P3} {u v : P3} {a b : ℝ}

theorem parallel (hs : S.Nonempty) (hu : u ≠ 0)
    (h : ∀ p ∈ S, inner ℝ p u = a ∨ inner ℝ p u = b) : success S := by
  by_cases eq : a = b
  · exact one hs hu (fun p hp => (h p hp).elim id (fun e => e.trans eq.symm))
  let A := S.filter fun p => inner ℝ p u = a
  let B := S.filter fun p => inner ℝ p u = b
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨v,hv,hor,_⟩ := commonOrthogonal3 u u
      let F (p : P3) := inner ℝ p v
      obtain ⟨w,hw⟩ := oddOffsetUnion (A.image F) (B.image F) (ha.image _) (hb.image _)
      let t := w/(b-a)
      have ht : t*(b-a) = w := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm eq))
      have h0 : v+t • u ≠ 0 := by
        intro he
        have e : inner ℝ (v+t • u) v = 0 := by rw [he,inner_zero_left]
        rw [inner_add_left,inner_smul_left,hor,mul_zero,add_zero,inner_self_eq_zero] at e
        exact hv e
      refine ⟨_,h0,?_⟩
      have hs' : S = A ∪ B := by
        ext p
        simp only [A,B,mem_union,mem_filter]
        exact ⟨fun hp => (h p hp).imp (fun e => ⟨hp,e⟩) (fun e => ⟨hp,e⟩),
          fun hl => hl.elim And.left And.left⟩
      have hi : S.image (fun p => inner ℝ p (v+t • u) - t*a) =
          A.image F ∪ (B.image F).image (fun y => y+w) := by
        conv => lhs;rw [hs']
        rw [image_union,image_image]
        congr 1
        · apply image_congr
          intro p hp
          dsimp only
          rw [inner_add_right,inner_smul_right,(mem_filter.mp hp).2,add_sub_cancel_right]
        · apply image_congr
          intro p hp
          dsimp only
          rw [inner_add_right,inner_smul_right,(mem_filter.mp hp).2]
          change inner ℝ p v + t*b - t*a = inner ℝ p v + w
          linarith
      rw [←shifted S _ (t*a),hi]
      exact hw
    · exact one hs hu (fun p hp =>
        (h p hp).resolve_right (fun e => hb ⟨p,mem_filter.mpr ⟨hp,e⟩⟩))
  · exact one hs hu (fun p hp =>
      (h p hp).resolve_left (fun e => ha ⟨p,mem_filter.mpr ⟨hp,e⟩⟩))

theorem twin (hs : S.Nonempty) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ p ∈ S, inner ℝ p u = a ∨ inner ℝ p v = b) : success S := by
  by_cases ind : ∀ t : ℝ, u + t • v ≠ 0
  · exact crossing hs hu hv ind h
  push Not at ind
  obtain ⟨t,ht⟩ := ind
  apply parallel (a := a) (b := -t*b) hs hu
  intro p hp
  refine (h p hp).imp id ?_
  intro e
  have he : inner ℝ p (u + t • v) = 0 := by rw [ht,inner_zero_right]
  rw [inner_add_right,inner_smul_right,e] at he
  linarith

#print axioms parallel
#print axioms twin
end PlanePair
end
end OddProjectionResearch
