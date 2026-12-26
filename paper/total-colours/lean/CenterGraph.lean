import CenterOrder
namespace ClackyTLIR
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

theorem reservoirCutTwoTotal (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℕ) (hc : ReservoirCut G p) : TwoTotal G := by
  classical
  obtain ⟨A,ha⟩ := Stars.prepare hc
  obtain ⟨R,t,hR,ht,ht0,hs⟩ := Stars.solveCounts hc ha
  let K := parityBad G p
  let O := parityOptionalHost G p
  have choices (v : V) : ∃ S : Finset V, S.card = t v ∧
      ∀ w ∈ S, O.Adj v w ∧ dg K w = 0 ∧ ¬ A.Adj v w := by
    by_cases hv : 2 ≤ dg K v
    · have hle : t v ≤ (O.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree,←dg_eq]
        exact (ht v).trans (hc.room v hv)
      obtain ⟨S,hS,he⟩ := exists_subset_card_eq hle
      refine ⟨S,he,?_⟩
      intro w hw
      have ho := (O.mem_neighborFinset v w).mp (hS hw)
      exact ⟨ho,hc.clean v w ho hv,ha.reserve v w hv ho⟩
    · have hv' : dg K v ≤ 1 := by omega
      exact ⟨∅,(ht0 v hv').symm,by simp⟩
  choose L hL hm using choices
  let J : SimpleGraph V :=
    { Adj := fun v w => w ∈ L v ∨ v ∈ L w
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun v h => O.loopless.irrefl v (hm v v (h.elim id id)).1⟩ }
  let B := (A ⊔ J) \ R
  have hJ : J ≤ O := by
    intro v w h
    rcases h with h|h
    · exact (hm v w h).1
    · exact (hm w v h).1.symm
  have hdis (v w : V) (h : A.Adj v w) (hj : J.Adj v w) : False := by
    rcases hj with hj|hj
    · exact (hm v w hj).2.2 h
    · exact (hm w v hj).2.2 h.symm
  have hdeg (v : V) (hv : 1 ≤ dg K v) : dg B v = dg A v + t v - dg R v := by
    have hsub : R ≤ A ⊔ J := fun _ _ h => Or.inl (ha.contains (hR h))
    have hit : J.neighborFinset v = L v := by
      ext w
      rw [mem_neighborFinset]
      refine ⟨fun h => ?_,fun h => Or.inl h⟩
      rcases h with h|h
      · exact h
      · have h0 : dg K v = 0 := (hm w v h).2.1
        omega
    have hd : dg J v = t v := by rw [dg_eq,←card_neighborFinset_eq_degree,hit,hL]
    rw [show B=(A ⊔ J) \ R from rfl,dg_sdiff _ _ hsub,dg_union_add hdis,hd]
  have hb : B ≤ parityBlueBase G p ⊔ O := by
    intro v w h
    rcases h.1 with h'|h'
    · exact ha.bound h'
    · exact Or.inr (hJ h')
  have hbg : B ≤ G := hb.trans (sup_le (fun _ _ h => h.1) (fun _ _ h => h.1))
  apply parityTwoTotalWithResidual G p hc.bits B hbg
  · intro v w h hq
    have hk : K.Adj v w := by
      rcases hb h with h'|h'
      · exact ⟨h'.1,h'.2,blueParity_eq_degreeParity G p v w h'.2 hq⟩
      · exact False.elim (blueParity_ne_cross G p hc.bits v w h'.2.1 h'.2.2 hq)
    have hh := hs v w hk
    unfold Stars.ok at hh
    rw [ite_eq_right h.2] at hh
    rw [hdeg v (dg_pos_of_adj hk),hdeg w (dg_pos_of_adj hk.symm)]
    exact hh
  · intro v w h hn he
    have hr : R.Adj v w := by
      by_contra h'
      exact hn ⟨Or.inl (ha.base ⟨h,he⟩),h'⟩
    have hk := hR hr
    have hh := hs v w hk
    unfold Stars.ok at hh
    rw [ite_eq_left hr] at hh
    rw [hdeg v (dg_pos_of_adj hk),hdeg w (dg_pos_of_adj hk.symm)]
    exact hh

/-- This includes all maximum-degree-three same-parity graphs, and
maximum-degree-four ones with pairwise disjoint edges among degree-four
vertices. Cross-parity edges are arbitrary. -/
theorem parityFourMatchingTwoTotal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (hind : FourMatching (paritySameGraph G)) : TwoTotal G := by
  obtain ⟨p,hp⟩ := fourMatchingCut G hd hind
  exact reservoirCutTwoTotal G p hp

#print axioms reservoirCutTwoTotal
#print axioms parityFourMatchingTwoTotal
end
end ClackyTLIR
