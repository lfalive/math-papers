import Interior
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace FourStack
variable (S : Four)


def combined (θ t : ℝ) :=
  insert (f θ S.left + t*S.h 0)
   (insert (f θ S.right + t*S.h 3) (move S θ t 1 ∪ move S θ t 2))

theorem actual (θ t : ℝ) :
    (body S).image (fun p => inner ℝ p (!₂[Real.cos θ,Real.sin θ,t] : P3)) = combined S θ t := by
  have he : (body S).image (fun p => inner ℝ p (!₂[Real.cos θ,Real.sin θ,t] : P3)) =
      (range 4).biUnion (move S θ t) := by
    unfold body
    rw [biUnion_image]
    apply biUnion_congr rfl
    intro i _
    simp only [move, levels,image_image]
    apply image_congr
    intro p _
    simp [f,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  rw [he]
  have a : move S θ t 0 = {f θ S.left + t*S.h 0} := by simp [move,levels,S.first]
  have b : move S θ t 3 = {f θ S.right + t*S.h 3} := by simp [move,levels,S.last]
  have e4 : range 4 = {0,1,2,3} := by decide
  rw [e4]
  ext z
  simp [combined,a,b]
  tauto

theorem projected (hno : ¬ wins S) (θ t : ℝ) : ¬Odd (combined S θ t).card := by
  intro h
  rw [←actual] at h
  apply hno
  refine ⟨_,?_,h⟩
  intro he
  rcases circle θ with hc|hs
  · exact hc (congrArg (fun v : P3 => v 0) he)
  · exact hs (congrArg (fun v : P3 => v 1) he)

theorem baseline (hno : ¬wins S) (θ t : ℝ) :
    ¬Odd ((move S θ t 1).card + (move S θ t 2).card) := by
  have hcard (i : ℕ) : (move S θ t i).card = (levels S θ i).card :=
    card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  rw [hcard,hcard]
  let v := max (R S 0 θ) (max (R S 1 θ) (R S 2 θ)) + 1
  have ht (i : ℕ) (hi : i < 3) : R S i θ < v := by
    unfold v
    refine lt_of_le_of_lt ?_ (lt_add_one _)
    interval_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hq : (range 3).filter (fun i => R S i θ = v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (ht i (mem_range.mp (mem_filter.mp hi).1)).ne (mem_filter.mp hi).2
  intro ho
  apply hno
  apply oddProjectionArbitraryDirectionInterfaces S.P S.h (fun i => L S i θ) (fun i => U S i θ)
    3 v _ _ (circle θ) (fun i => lower S i θ) (fun i => upper S i θ)
    (fun i => bounds S i θ) S.inc (fun i hi => (ht i hi).le)
  change Odd ((∑ i ∈ range 4, (levels S θ i).card) +
    ((range 3).filter (fun i => R S i θ = v)).card)
  have ha : (levels S θ 0).card = 1 := by simp [levels,S.first]
  have hb : (levels S θ 3).card = 1 := by simp [levels,S.last]
  rw [hq,card_empty,add_zero]
  simp only [sum_range_succ,sum_range_zero,zero_add,ha,hb]
  rw [Nat.odd_iff] at ho ⊢
  omega

#print axioms projected
#print axioms baseline
end FourStack
end
end OddProjectionResearch
