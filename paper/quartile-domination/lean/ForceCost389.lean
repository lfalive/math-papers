import PressureNum389
import Calm389

/-! Changes of one row under forcing an additional vertex into the seed. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

variable {V : Type} [DecidableEq V] {R : Lin V}

theorem independent_mom (hr : coupled R ∅) (U : Finset V) : mom R U = p^U.card := by
  simp [hr.2,count,arcs]

theorem independent_row (hr : coupled R ∅) {A : Finset V} {v : V} (hv : v ∉ A)
    (f : ℕ → ℝ) : R (fun X => ind (v ∈ X)*f (hits A X)) = p * bin p A.card f := by
  have h : ∀ U ⊆ A, mom R (insert v U) = p * mom R U := by
    intro U hU
    rw [independent_mom hr,independent_mom hr,card_insert_of_notMem (fun h => hv (hU h)),
      pow_succ']
  rw [indep_on h _ (by intro X; rw [hits_stable (Subset.refl A)]),
    bin_avg (fun U _ => independent_mom hr U)]

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {F : Finset V} {u v : V}

theorem direct (hr : coupled R ∅) (hv : calm G F v) :
    score G R F v = value p (G.degree v) :=
  score_neutral G hv.1 hv.2 fun U _ => independent_mom hr U

theorem self_exact (hr : coupled R ∅) (hv : calm G F v) :
    score G R (insert v F) v - score G R F v + tax (G.degree v) = raise (G.degree v) := by
  have he : ∀ X, entry G v (insert v F ∪ X) =
      alpha + due 1 (hits (G.neighborFinset v) X) := by
    intro X
    have h : G.neighborFinset v ∩ (insert v F ∪ X) = G.neighborFinset v ∩ X := by
      have h0 := disjoint_iff_inter_eq_empty.mp hv.2
      rw [inter_union_distrib_left,show G.neighborFinset v ∩ insert v F =
        G.neighborFinset v ∩ F by ext; simp]
      rw [h0,empty_union]
    rw [entry_eq,count_hits,hits,h,hits]
    simp [Tree.mark]
  rw [direct G hr hv,score]
  simp_rw [he]
  rw [add,const,hr.mass_one,bin_avg (fun U _ => independent_mom hr U),
    card_neighborFinset_eq_degree,value_expand,raise,r]
  unfold diff
  rw [bin_sub]
  ring

theorem near_exact (hr : coupled R ∅) (hv : calm G F v) (hu : G.Adj v u) :
    score G R F v - score G R (insert u F) v - tax (G.degree v) = fall (G.degree v) := by
  let A := (G.neighborFinset v).erase u
  have hA : u ∉ A := notMem_erase _ _
  have hv' : v ∉ A := by simp [A]
  have hu' : u ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hu
  have hA' : A.card = G.degree v-1 := by
    unfold A
    rw [card_erase_of_mem hu',card_neighborFinset_eq_degree]
  have he : ∀ X, entry G v (insert u F ∪ X) =
      ind (v ∈ X)*alpha + shift (due 0) (hits A X) - ind (v ∈ X)*shift diff (hits A X) := by
    intro X
    have hp : Disjoint A (insert u F) :=
      disjoint_insert_right.mpr ⟨hA,hv.2.mono_left (erase_subset _ _)⟩
    have hz : hits (G.neighborFinset v) (insert u F ∪ X) = hits A X + 1 := by
      have hh := hits_more hA (insert u F ∪ X)
      rw [show insert u A = G.neighborFinset v from insert_erase hu',
        ite_eq_left (by simp)] at hh
      rw [hh,hits,hits,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hp,empty_union]
    rw [entry,count_hits,hz]
    simp [hv.1,hu.ne,shift]
  rw [direct G hr hv,score]
  simp_rw [he]
  rw [sub,add,scale',average_mem (hr.single (by simp [simple]) v),
    bin_avg (fun U _ => independent_mom hr U),independent_row hr hv',hA',fall]
  have hd : G.degree v = G.degree v-1+1 := by
    have h1 := card_pos.mpr (show (G.neighborFinset v).Nonempty from ⟨u,hu'⟩)
    rw [card_neighborFinset_eq_degree] at h1
    omega
  rw [value]
  conv_lhs => enter [1,1,2]; rw [hd,bin_succ]
  unfold shift mix diff
  simp only [bin_mix,bin_sub,r]
  ring


omit [Fintype V] in
theorem self_le (hr : coupled R ∅) (hu : u ∉ F) :
    score G R (insert u F) u - score G R F u ≤ scaleP * (2 * P) := by
  have h : ∀ X, entry G u (insert u F ∪ X) - entry G u (F ∪ X) ≤
      alpha * (1-ind (u ∈ X)) := by
    intro X
    by_cases hx : u ∈ X
    · rw [insert_union,insert_eq_of_mem (mem_union_right _ hx),sub_self,ind_true _ hx]
      simp
    · have h1 := diff_nn (cnt G u (F ∪ X))
      have h2 : cnt G u (insert u F ∪ X) = cnt G u (F ∪ X) := by
        rw [insert_union,cnt,filter_insert,ite_eq_right (G.loopless.irrefl u)]
        rfl
      rw [entry,entry,h2]
      simp [hx,hu]
      linarith
  rw [score,score,← sub]
  refine (hr.1.mono h).trans_eq ?_
  rw [scale,sub,average_mem (hr.single (by simp [simple]) u)]
  change alpha * (mass R - p) = _
  rw [hr.mass_one,scaleP,r]
  have := Ppos
  field_simp

omit [Fintype V] in
theorem other_le (hr : coupled R ∅) (hu : v ≠ u) :
    score G R (insert u F) v ≤ score G R F v := by
  apply hr.1.mono
  intro X
  rw [entry_eq,entry_eq]
  have e : (v ∈ insert u F ∪ X) ↔ v ∈ F ∪ X := by simp [hu]
  have he : Tree.mark (insert u F ∪ X) v = Tree.mark (F ∪ X) v := by simp [Tree.mark,hu]
  rw [ind_congr e,he]
  have hm : Tree.mark (F ∪ X) v ≤ 1 := by unfold Tree.mark; split <;> omega
  exact add_le_add le_rfl (due_mono hm (cnt_mono G v (by rw [insert_union]; exact subset_insert _ _)))

#print axioms self_exact
#print axioms near_exact
end
end WoW389.Lottery
