import Shape389

/-! Expected cost with only the centre couplings retained. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith
variable {V : Type} [DecidableEq V]

theorem nbr_ports (H : Net V) (v : V) : nbr (ports H v) v = nbr H v := by
  ext u
  simp [mem_nbr,ports]

theorem edge_free {v : V} {U : Finset V} (H : Net V) (hv : v ∉ U) :
    count (ports H v) U = 0 := by
  unfold count arcs ports
  apply card_eq_zero.mpr
  ext e
  simp
  grind

theorem value_expand (d : ℕ) : value p d =
    p*alpha + bin p d (due 0) - p*bin p d diff := by
  unfold value mix diff
  rw [bin_mix,bin_sub]
  ring

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {F : Finset V} {v : V}
  {H : Net V} {L : Lin V}

theorem nbr_sub (hu : usable G F H) (v : V) : nbr H v ⊆ G.neighborFinset v := by
  intro x hx
  apply (G.mem_neighborFinset _ _).mpr
  rcases mem_nbr.mp hx with h|h
  · exact (hu.2 _ h).1
  · exact (hu.2 _ h).1.symm

theorem calm_score (hl : coupled L H) (hs : simple H) (hv : calm G F v) :
    score G L F v = p*alpha + L (fun X => due 0 (hits (G.neighborFinset v) X)) -
      given L v (fun X => diff (hits (G.neighborFinset v) X)) := by
  have he : ∀ X, hits (G.neighborFinset v) (F ∪ X) = hits (G.neighborFinset v) X := by
    intro X
    rw [hits,hits,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hv.2,empty_union]
  have e : ∀ X, entry G v (F ∪ X) =
      ind (v ∈ X)*alpha + due 0 (hits (G.neighborFinset v) X) -
        ind (v ∈ X)*diff (hits (G.neighborFinset v) X) := by
    intro X
    rw [entry,count_hits,he]
    simp [hv.1]
  unfold score
  simp_rw [e]
  rw [sub,add,scale',average_mem (hl.single hs _),given_apply]

theorem star_value (hu : usable G F H) (hv : live G F v) (hl : coupled L (ports H v)) :
    score G L F v = value p (G.degree v) - gain (G.degree v) (degree H v) := by
  let H' := ports H v
  let A := G.neighborFinset v
  have hs := hu.1.1.sub (show H' ⊆ H from filter_subset _ _)
  have hz : v ∉ A := by simp [A]
  have he : ∀ U ⊆ A, mom L U = p^U.card := by
    intro U hU
    rw [hl.2,edge_free H (fun h => hz (hU h)),pow_zero,mul_one]
  have hc : ∀ U ⊆ A, mom (given L v) U = p*p^U.card*rho^(nbr H v ∩ U).card := by
    intro U hU
    rw [hl.center hs hz U hU,edge_free H (fun h => hz (hU h)),spike_sum,zero_add,nbr_ports]
  rw [calm_score G hl hs hv.1,bin_avg he,average_star (nbr_sub G hu v) p hc,
    card_neighborFinset_eq_degree,card_nbr hu.1.1,value_expand,gain,starMean]
  ring

theorem ordinary (hu : usable G F H) (hl : coupled L H) (hv : live G F v)
    (hd : G.degree v ≤ 4 ∨ 12 ≤ G.degree v) :
    score G L F v ≤ value p (G.degree v) - gain (G.degree v) (degree H v) := by
  obtain ⟨R,hr,he⟩ := star G hu hl v hv hd
  exact he.trans_eq (star_value G hu hv hr)

#print axioms ordinary
end
end WoW389.Lottery
