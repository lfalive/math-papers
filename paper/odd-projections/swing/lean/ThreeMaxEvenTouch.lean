import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases
namespace OddProjectionResearch
open Finset
theorem three_max_even_touch (R:ℕ→ℝ) (C:ℕ)
    (hC:¬Odd C)
    (hT:¬Odd (C+((range 3).filter (fun i=>R i=max (R 0) (max (R 1) (R 2)))).card)):
    (R 0=R 1 ∧ R 2<R 0)∨(R 0=R 2 ∧ R 1<R 0)∨(R 1=R 2 ∧ R 0<R 1):=by
  classical
  let t:=max (R 0) (max (R 1) (R 2))
  change ¬Odd (C+((range 3).filter (fun i=>R i=t)).card) at hT
  have h0:R 0≤t:=le_max_left _ _
  have h1:R 1≤t:=(le_max_left _ _).trans (le_max_right _ _)
  have h2:R 2≤t:=(le_max_right _ _).trans (le_max_right _ _)
  have hEq:R 0=t ∨ R 1=t ∨ R 2=t:=by
    dsimp[t]
    rcases le_total (R 0) (max (R 1) (R 2)) with H|H
    · rw[max_eq_right H]
      rcases le_total (R 1) (R 2) with H'|H'
      · exact Or.inr (Or.inr (max_eq_right H').symm)
      · exact Or.inr (Or.inl (max_eq_left H').symm)
    · exact Or.inl (max_eq_left H).symm
  have hc:((range 3).filter (fun i=>R i=t)).card=
      (if R 0=t then 1 else 0)+(if R 1=t then 1 else 0)+(if R 2=t then 1 else 0) := by
    rw[show range 3=({0,1,2}:Finset ℕ) by decide]
    simp only[filter_insert,filter_singleton]
    split_ifs <;> decide
  rw[hc] at hT
  rw[Nat.not_odd_iff_even] at hC hT
  obtain ⟨u,hu⟩:=hC
  obtain ⟨v,hv⟩:=hT
  split_ifs at hv with H0 H1 H2
  all_goals (try omega)
  all_goals (try tauto)
  all_goals grind
#print axioms three_max_even_touch
end OddProjectionResearch
