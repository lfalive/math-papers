import RootDP389

/-! A uniform bound on the cost at every active vertex of a usable net. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H : Net V} {F : Finset V} {L : Lin V} {v : V}

theorem shallow (hu : usable G F H) (hl : coupled L H) (hv : live G F v)
    (he : count H (G.neighborFinset v) = 0) :
    score G L F v ≤ value p (G.degree v) - gain (G.degree v) (degree H v) := by
  have hD : ports H v ⊆ H := filter_subset _ _
  obtain ⟨R,hr⟩ := coupled_exists (hu.1.sub hD)
  refine le_trans (prune G v hD hr hu ?_ hl) (star_value G hu hv hr).le
  intro e h _ hx hy _
  have ha : e ∈ arcs H (G.neighborFinset v) :=
    mem_filter.mpr ⟨h,(G.mem_neighborFinset _ _).mpr hx,(G.mem_neighborFinset _ _).mpr hy⟩
  exact False.elim ((card_pos.mpr ⟨e,ha⟩).ne' he)

theorem middle (hu : usable G F H) (hl : coupled L H) (hv : live G F v)
    (hd : 5 ≤ G.degree v) (hd' : G.degree v ≤ 11)
    (he : 0 < count H (G.neighborFinset v)) (hk : G.degree v ≤ 6 → 1 ≤ degree H v) :
    score G L F v ≤ value p (G.degree v) - gain (G.degree v) (degree H v) +
      DP.rate (G.degree v) * count H (G.neighborFinset v) := by
  let A := G.neighborFinset v
  have ha : A.card = G.degree v := G.card_neighborFinset_eq_degree _
  have hv' : v ∉ A := by simp [A]
  have hb : nbr H v ⊆ A := nbr_sub G hu _
  have hp := DP.profile hu.1 hv' hb
  rw [ha] at hp
  have hc := DP.audit hd hd' he (hu.1.2 v) hk hp
  obtain ⟨h0,h1,hr⟩ := DP.compare_ok ((hu.1.2 v).trans (by omega)) hc
  have hA : A.card ≤ 11 := ha.trans_le hd'
  have h2 := DP.law_upper DP.accepted hu.1.1 (DP.fit_basic hu.1 _) hA
    (hl.law A) zero_le_one h0
  have h3 := DP.law_upper DP.accepted hu.1.1 (DP.fit_given hu.1 hv') hA
    (hl.center hu.1.1 hv') p_ok.1.le h1
  rw [DP.pay_zero,one_mul] at h2
  rw [DP.pay_one] at h3
  change given L v (-(fun X => diff (hits A X))) ≤ _ at h3
  rw [map_neg] at h3
  rw [calm_score G hl hu.1.1 hv.1,value_expand,gain]
  unfold A at *
  linarith only [h2,h3,hr]

theorem active_cost (hu : usable G F H) (hl : coupled L H) (hv : live G F v)
    (hk : 5 ≤ G.degree v → G.degree v ≤ 6 → 1 ≤ degree H v) :
    score G L F v ≤ value p (G.degree v) - gain (G.degree v) (degree H v) +
      DP.rate (G.degree v) * count H (G.neighborFinset v) := by
  rcases (count H (G.neighborFinset v)).eq_zero_or_pos with he|he
  · simpa only [he,Nat.cast_zero,mul_zero,add_zero] using shallow G hu hl hv he
  by_cases hd : G.degree v ≤ 4 ∨ 12 ≤ G.degree v
  · exact (ordinary G hu hl hv hd).trans (le_add_of_nonneg_right (by unfold DP.rate; positivity))
  · exact middle G hu hl hv (by omega) (by omega) he (hk (by omega))

#print axioms active_cost
end
end WoW389.Lottery
