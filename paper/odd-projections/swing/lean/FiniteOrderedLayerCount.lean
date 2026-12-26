import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases
namespace OddProjectionResearch
open Finset
noncomputable section
abbrev P3 := EuclideanSpace ℝ (Fin 3)

/-- Ordered finite real layers with disjoint interiors can meet only at
adjacent endpoints; the exact loss of distinct levels counts such interfaces. -/
theorem finite_ordered_layer_union_count (S : ℕ→Finset ℝ) (L U:ℕ→ℝ)
    (hL : ∀ i, L i ∈ S i) (hU : ∀ i, U i ∈ S i)
    (hbounds : ∀ i, ∀ x∈S i, L i≤x ∧ x≤U i)
    (n:ℕ) (horder : ∀ i<n, U i≤L (i+1)) :
    ((range (n+1)).biUnion S).card + ((range n).filter (fun i=>U i=L (i+1))).card =
      ∑ i∈range (n+1), (S i).card := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      have ih := ih (fun i hi=>horder i (by omega))
      have hmon (i j:ℕ) (hij:i≤j) (hjn:j≤n+1): U i≤U j:=by
        induction j with
        | zero =>
          have H:i=0:=by omega
          rw[H]
        | succ j J =>
          by_cases H:i=j+1
          · rw[H]
          · exact (J (by omega) (by omega)).trans ((horder j (by omega)).trans (hbounds (j+1) _ (hL (j+1))).2)
      let A:=(range (n+1)).biUnion S
      let B:=S (n+1)
      have hboundA (x:ℝ) (hx:x∈A):x≤U n:=by
        obtain ⟨i,hi,hx⟩:=mem_biUnion.mp hx
        exact (hbounds i x hx).2.trans (hmon i n (by have H:=mem_range.mp hi;omega) (by omega))
      have hUn:U n∈A:=mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),hU n⟩
      have hB : B.card=(S (n+1)).card := rfl
      have hc := card_union_add_card_inter A B
      have hA : (range (n+1+1)).biUnion S = A∪B:=by
        rw[range_add_one,biUnion_insert];exact union_comm _ _
      have hsum : (∑ i∈range (n+1+1), (S i).card)=(∑ i∈range (n+1), (S i).card)+(S (n+1)).card := sum_range_succ _ _
      rw [hA,hsum]
      by_cases hEq:U n=L (n+1)
      · have hI:A∩B={U n}:=by
          ext x
          rw [mem_inter,mem_singleton]
          constructor
          · intro hx
            have HH:=hboundA x hx.1
            have H2: L (n+1)≤x:=(hbounds _ _ hx.2).1
            linarith
          · rintro rfl
            exact ⟨hUn,by change U n∈S (n+1);rw[hEq];exact hL _⟩
        rw [hI,card_singleton] at hc
        have hf:((range (n+1)).filter (fun i=>U i=L (i+1))).card=
            ((range n).filter (fun i=>U i=L (i+1))).card+1 := by
          rw [range_add_one,filter_insert]
          simp [hEq,mem_filter,mem_range]
        rw [hf]
        change A.card+_=_ at ih
        change (A∪B).card+_=_
        omega
      · have hI:A∩B=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hx,hy⟩:=mem_inter.mp hx
          have HH:=hboundA x hx
          have H2: L (n+1)≤x:=(hbounds _ _ hy).1
          have hle:=horder n (by omega)
          exact hEq (by linarith)
        rw[hI,card_empty] at hc
        have hf:((range (n+1)).filter (fun i=>U i=L (i+1))).card=
            ((range n).filter (fun i=>U i=L (i+1))).card := by
          rw [range_add_one,filter_insert]
          simp[hEq]
        rw[hf]
        change A.card+_=_ at ih
        omega

#print axioms finite_ordered_layer_union_count
end
end OddProjectionResearch
