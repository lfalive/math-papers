import Calm389

/-! Removing all internal couplings for a particular row, with an optional
star of retained incident edges. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem prune_aux {F : Finset V} (v : V) (D : Net V) {R : Lin V} (hr : coupled R D)
    (E : Net V) (hd : Disjoint E D) (hu : usable G F (E ∪ D))
    (ha : ∀ e ∈ E, G.Adj v e.1 → G.Adj v e.2 → calm G F v → 12 ≤ G.degree v)
    {L : Lin V} (hl : coupled L (E ∪ D)) : score G L F v ≤ score G R F v := by
  induction E using Finset.induction_on generalizing L with
  | empty =>
    rw [empty_union] at hl
    have h : L = R := lin_ext fun U => (hl.2 U).trans (hr.2 U).symm
    rw [h]
  | @insert e E he ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hn,hE⟩ := disjoint_insert_left.mp hd
    rw [insert_union] at hu hl
    have hu' := usable.sub G hu (subset_insert _ _)
    obtain ⟨P,hp⟩ := coupled_exists hu'.1
    have hm : (x,y) ∉ E ∪ D := by simp [he,hn]
    refine le_trans ?_ (ih hE hu' (fun _ hw => ha _ (mem_insert_of_mem hw)) hp)
    exact split_le hm hl hp _ (split_cost G hm hu hp v (ha _ (mem_insert_self _ _)))

theorem prune {F : Finset V} (v : V) {D H : Net V} (hD : D ⊆ H) {R : Lin V}
    (hr : coupled R D) (hu : usable G F H)
    (ha : ∀ e ∈ H, e ∉ D → G.Adj v e.1 → G.Adj v e.2 → calm G F v → 12 ≤ G.degree v)
    {L : Lin V} (hl : coupled L H) : score G L F v ≤ score G R F v := by
  have h : H \ D ∪ D = H := sdiff_union_of_subset hD
  exact prune_aux G v D hr (H \ D)
    (disjoint_left.mpr fun _ he => (mem_sdiff.mp he).2)
    (by rwa [h]) (fun e he => ha e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2) (by rwa [h])

theorem inactive {F : Finset V} {H : Net V} {R L : Lin V} (hr : coupled R ∅)
    (hu : usable G F H) (hl : coupled L H) (v : V) (hm : 3 ≤ G.degree v)
    (hv : ¬live G F v) : score G L F v ≤ score G R F v := by
  refine prune G v (empty_subset _) hr hu ?_ hl
  intro _ _ _ _ _ hc
  by_contra! hd
  exact hv ⟨hc,hm,by omega⟩

theorem star {F : Finset V} {H : Net V} {L : Lin V}
    (hu : usable G F H) (hl : coupled L H) (v : V) (hv : live G F v)
    (hd : G.degree v ≤ 4 ∨ 12 ≤ G.degree v) :
    ∃ R, coupled R (ports H v) ∧ score G L F v ≤ score G R F v := by
  have hD : ports H v ⊆ H := filter_subset _ _
  obtain ⟨R,hr⟩ := coupled_exists (hu.1.sub hD)
  refine ⟨R,hr,prune G v hD hr hu ?_ hl⟩
  intro e he _ h1 h2 _
  exact hd.resolve_left (fun h => (hu.2 e he).2.2.2.2 v hv h h1 h2)

#print axioms inactive
#print axioms star
end
end WoW389.Lottery
