import Actual
import PivotCount
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace FourStack
variable (S : Four)


lemma turned (t : ℝ → ℝ) (hc : Continuous t) (i : ℕ)
    (h : ∀ θ, L S i θ < t θ ∧ t θ < U S i θ) :
    {θ | t θ ∈ levels S θ i}.Nonempty := by
  apply continuous_hit (S.hp i) f t fcont hc fpi
  · intro θ
    obtain ⟨p,hp,he⟩ := mem_image.mp (lower S i θ)
    exact ⟨p,hp,he.trans_lt (h θ).1⟩
  · intro θ
    obtain ⟨p,hp,he⟩ := mem_image.mp (upper S i θ)
    exact ⟨p,hp, (h θ).2.trans_eq he.symm⟩

lemma on_level (v : ℝ) (θ t : ℝ) (i : ℕ) :
    v ∈ move S θ t i ↔ v - t*S.h i ∈ levels S θ i := by
  rw [move,mem_image]
  simp only [←eq_sub_iff_add_eq,exists_eq_right]

theorem exclusive (hno : ¬wins S) (h : dips S) (θ : ℝ) :
    leftTarget S θ ∈ levels S θ 1 ↔ rightTarget S θ ∉ levels S θ 2 := by
  let t := R S 1 θ
  let z := U S 1 θ + t*S.h 1
  have he : z = L S 2 θ + t*S.h 2 := meeting S θ
  obtain ⟨⟨_,ha⟩,hb,_⟩ := inside S h θ
  have hl : f θ S.left + t*S.h 0 < z := by
    unfold leftTarget at ha
    unfold z t
    linarith
  have hr : z < f θ S.right + t*S.h 3 := by
    unfold rightTarget at hb
    rw [he]
    unfold t
    linarith
  have a : z ∈ move S θ t 1 := mem_image.mpr ⟨_,upper S 1 θ,rfl⟩
  have b : z ∈ move S θ t 2 := mem_image.mpr ⟨_,lower S 2 θ,he.symm⟩
  have left (x : ℝ) (hx : x ∈ move S θ t 1) : x ≤ z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact add_le_add_left (bounds S _ _ _ hy).2 _
  have right (x : ℝ) (hx : x ∈ move S θ t 2) : z ≤ x := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [he]
    exact add_le_add_left (bounds S _ _ _ hy).1 _
  have e := pivot_parity _ _ _ _ z hl hr a b left right (baseline S hno θ t) (projected S hno θ t)
  rw [on_level,on_level,add_sub_assoc,add_sub_assoc,←mul_sub,←mul_sub] at e
  exact e

theorem pivot (h : dips S) : wins S := by
  by_contra hn
  have hl : Continuous (leftTarget S) := (fcont S.left).add ((Rcont S 1).mul continuous_const)
  have hr : Continuous (rightTarget S) := (fcont S.right).add ((Rcont S 1).mul continuous_const)
  exact hit_contradiction (hit_closed (S.P 1) f _ fcont hl) (hit_closed (S.P 2) f _ fcont hr)
    (exclusive S hn h) (turned S _ hl 1 (fun θ => (inside S h θ).1))
    (turned S _ hr 2 (fun θ => (inside S h θ).2))

#print axioms exclusive
#print axioms pivot
end FourStack
end
end OddProjectionResearch
