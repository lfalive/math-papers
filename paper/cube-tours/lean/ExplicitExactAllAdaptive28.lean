import ExplicitExactConditional28
import WeightedMassFinal28
import Near28CornerFinal
import SharpRadius28
import ExplicitExactAllAdaptive29
namespace TourHigh
open Finset SimpleGraph
noncomputable section

theorem exact_cube_tour_dimension28
    (X : Finset (Fin 28→ℝ)) (hbox : ∀ x∈X,∀ i,x i∈Set.Icc (0:ℝ) 1) :
    ∃ f : Fin X.card ≃ X,
      (∑ i,(Real.sqrt (∑ j, ((f i).val j-(f (finRotate X.card i)).val j)^2))^28)
      ≤2*(Real.sqrt (28:ℝ))^28 :=
  exact_cube_tour_dimension28_conditional (fun Y hy hsmall =>
    near_corner_unlimited_tour_shell_radius28 Y hy (21/20) (by norm_num) le_rfl (fun x hx => radius_of_deficit_28 x (hy x hx) (hsmall x hx))) X hbox
    (fun p s hp hs=>weighted28_real_mass_lower p hp s hs)

theorem exact_cube_tour_all_ge28 (d : ℕ) (hd : 28≤d)
    (X : Finset (Fin d→ℝ)) (hbox : ∀ x∈X,∀ i,x i∈Set.Icc (0:ℝ) 1) :
    ∃ f : Fin X.card ≃ X,
      (∑ i,(Real.sqrt (∑ j, ((f i).val j-(f (finRotate X.card i)).val j)^2))^d)
      ≤2*(Real.sqrt (d:ℝ))^d := by
  by_cases h : 29≤d
  · exact exact_cube_tour_all_ge29 d h X hbox
  · have H : d=28 := by omega
    subst d
    exact exact_cube_tour_dimension28 X hbox

theorem exact_cube_tour_all_ge28_rpow (d : ℕ) (hd : 28≤d)
    (X : Finset (Fin d→ℝ)) (hbox : ∀ x∈X,∀ i,x i∈Set.Icc (0:ℝ) 1) :
    ∃ f : Fin X.card ≃ X,
      (∑ i,(Real.sqrt (∑ j, ((f i).val j-(f (finRotate X.card i)).val j)^2))^d)
      ≤2*(d:ℝ)^((d:ℝ)/2) := by
  rw [←dim_power_factor d (by omega),dim_sqrt_power_factor]
  exact exact_cube_tour_all_ge28 d hd X hbox

#print axioms exact_cube_tour_dimension28
#print axioms exact_cube_tour_all_ge28
#print axioms exact_cube_tour_all_ge28_rpow
end
end TourHigh
