import Wide
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace FourStack

theorem singleton_ends_long_middle
    (P : ℕ → Finset (ℝ × ℝ)) (hp : ∀ i,(P i).Nonempty) (h : ℕ → ℝ)
    (hheight : ∀ i < 3,h i < h (i+1)) (hc0 : (P 0).card = 1) (hc3 : (P 3).card = 1)
    (hgap : (h 1 - h 0) + (h 3 - h 2) ≤ h 2 - h 1) :
    ∃ u : P3, u ≠ 0 ∧ Odd (((range 4).biUnion (fun i =>
      (P i).image (fun y => (!₂[y.1,y.2,h i] : P3)))).image (fun p => inner ℝ p u)).card := by
  obtain ⟨l,hl⟩ := card_eq_one.mp hc0
  obtain ⟨r,hr⟩ := card_eq_one.mp hc3
  exact wide_middle ⟨P,hp,h,hheight,l,r,hl,hr⟩ hgap

theorem singleton_ends_long_middle_set
    (P : ℕ → Finset (ℝ × ℝ)) (hp : ∀ i,(P i).Nonempty) (h : ℕ → ℝ)
    (hheight : ∀ i < 3,h i < h (i+1)) (hc0 : (P 0).card = 1) (hc3 : (P 3).card = 1)
    (hgap : (h 1 - h 0) + (h 3 - h 2) ≤ h 2 - h 1) :
    ∃ u : P3, u ≠ 0 ∧ Odd (Set.image (fun p => inner ℝ p u) ((range 4).biUnion
      (fun i => (P i).image (fun y => (!₂[y.1,y.2,h i] : P3))) : Set P3)).ncard := by
  obtain ⟨u,hu,ho⟩ := singleton_ends_long_middle P hp h hheight hc0 hc3 hgap
  exact ⟨u,hu,by rw [←coe_image,Set.ncard_coe_finset];exact ho⟩

#print axioms singleton_ends_long_middle
#print axioms singleton_ends_long_middle_set
end FourStack
end
end OddProjectionResearch
