import ArbitraryDirectionInterfaces
import FixedDoubleMaxPair
import ThreeMaxEvenTouch
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- For four unrelated layers, failure of odd projection forces exactly two
of the three adjacent support ratios to maximize, in every nonzero direction. -/
theorem four_layer_first_touch_obstruction (P:ℕ→Finset (ℝ×ℝ)) (h L U:ℕ→ℝ)
    (α β:ℝ) (hdir:α≠0 ∨ β≠0)
    (hL:∀ i,L i∈(P i).image (fun x:ℝ×ℝ=>α*x.1+β*x.2))
    (hU:∀ i,U i∈(P i).image (fun x:ℝ×ℝ=>α*x.1+β*x.2))
    (hbound:∀ i,∀ x∈(P i).image (fun x:ℝ×ℝ=>α*x.1+β*x.2),L i≤x ∧ x≤U i)
    (hheight:∀ i<3,h i<h (i+1))
    (hno:¬∃ u:P3,u≠0 ∧ Odd (((range 4).biUnion (fun i=>(P i).image (fun x:ℝ×ℝ=>(!₂[x.1,x.2,h i]:P3)))).image (fun p=>inner ℝ p u)).card) :
    let f:= (U 0-L 1)/(h 1-h 0)
    let g:= (U 1-L 2)/(h 2-h 1)
    let z:= (U 2-L 3)/(h 3-h 2)
    (f=g ∧ z<f)∨(f=z ∧ g<f)∨(g=z ∧ f<g) := by
  classical
  dsimp only
  let R:=fun i=>(U i-L (i+1))/(h (i+1)-h i)
  let t:=max (R 0) (max (R 1) (R 2))
  let C:=∑ i∈range 4,((P i).image (fun x:ℝ×ℝ=>α*x.1+β*x.2)).card
  have hmax:∀ i<3,R i≤t:=by
    intro i hi
    interval_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hnot (v:ℝ) (hp:∀ i<3,R i≤v):
      ¬Odd (C+((range 3).filter (fun i=>R i=v)).card) := by
    intro H
    exact hno (oddProjectionArbitraryDirectionInterfaces P h L U 3 v α β hdir hL hU hbound hheight hp H)
  have hempty: (range 3).filter (fun i=>R i=t+1)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have H:=mem_filter.mp hi
    have HH:=hmax i (mem_range.mp H.1)
    linarith [H.2]
  have Hlarge:=hnot (t+1) (fun i hi=>by have H:=hmax i hi;linarith)
  rw[hempty,card_empty,add_zero] at Hlarge
  have hcount:=hnot t hmax
  exact three_max_even_touch R C Hlarge hcount

#print axioms four_layer_first_touch_obstruction
end
end OddProjectionResearch
