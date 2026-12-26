import CenterCounts
namespace ClackyTLIR.Stars
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Leaves precede all centers. A leaf which has an earlier neighbor
belongs to an isolated edge, handled by the initial joint selection. -/
theorem solveCounts {G A : SimpleGraph V} {p : V → ℕ}
    (hc : ReservoirCut G p) (ha : Prepared G p A) :
    ∃ (R : SimpleGraph V) (t : V → ℕ), R ≤ parityBad G p ∧
      (∀ v, t v ≤ dg (parityBad G p) v) ∧ (∀ v, dg (parityBad G p) v ≤ 1 → t v = 0) ∧
      ∀ v w, (parityBad G p).Adj v w →
        ok (dg G) (blueParity G p) (fun i => dg A i + t i - dg R i) R v w := by
  classical
  let K := parityBad G p
  let O := parityOptionalHost G p
  let n := Fintype.card V
  let idx (v : V) := (Fintype.equivFin V v).val
  have hi (v : V) : idx v < n := (Fintype.equivFin V v).isLt
  let height (v : V) := if 2 ≤ dg K v then n+idx v else idx v
  have hinj : Function.Injective height := by
    intro v w he
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    change idx v = idx w
    have := hi v
    have := hi w
    dsimp [height] at he
    split_ifs at he <;> omega
  let S (v : V) := (K.neighborFinset v).filter (fun w => height w < height v)
  have hh (v w : V) (hw : w ∈ S v) : height w < height v := (mem_filter.mp hw).2
  have hm (v : V) : (S v).card ≤ dg K v := by
    rw [dg_eq,←card_neighborFinset_eq_degree];exact card_le_card (filter_subset _ _)
  have ch (v : V) (old : V → State V) :
      ∃ s, Local (dg A) (dg G) (blueParity G p) (dg K) S v s old := by
    by_cases h : 2 ≤ dg K v
    · apply local_center _ _ _ _ _ _ _ h ((hm v).trans (DengQiu.dg_mono ha.contains v))
        _ (blueParity_le _ _ _)
      have ht : O.neighborFinset v ⊆ (G \ A).neighborFinset v := by
        intro w hw
        have h' := (O.mem_neighborFinset _ _).mp hw
        exact ((G \ A).mem_neighborFinset _ _).mpr ⟨h'.1,ha.reserve v w h h'⟩
      have hu := card_le_card ht
      rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,←dg_eq,←dg_eq,
        dg_sdiff _ _ ha.le] at hu
      have h1 : dg K v ≤ dg O v := hc.room v h
      have h2 := DengQiu.dg_mono ha.le v
      have h3 := hm v
      omega
    · have hv : dg K v ≤ 1 := by omega
      apply local_leaf _ _ _ _ _ _ _ hv (hm v)
      intro w hw
      have hvw := (K.mem_neighborFinset _ _).mp (mem_filter.mp hw).1
      have hw1 : dg K w ≤ 1 := by
        have hlt := hh v w hw
        have := hi v
        dsimp [height] at hlt
        split_ifs at hlt <;> omega
      refine ⟨hw1,dg_pos_of_adj (ha.contains hvw),dg_pos_of_adj (ha.contains hvw.symm),
        DengQiu.dg_mono ha.le _,DengQiu.dg_mono ha.le _,hvw.2.2,?_,ha.safe v w hvw hv hw1⟩
      have h1 := hvw.2.1
      have h2 := hvw.2.2
      unfold blueParity;omega
  obtain ⟨s,hs⟩ := choose_ordered _ _ _ _ _ height hh ch
  exact numerical K (dg A) (dg G) (blueParity G p) height S hinj (fun _ => rfl) s hs

#print axioms solveCounts
end
end ClackyTLIR.Stars
