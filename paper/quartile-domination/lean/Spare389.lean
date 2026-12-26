import Scale389
open SimpleGraph Finset
namespace WoW389.Batch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def spare (t : ℕ) (x : World V) :=
  univ.filter fun u => (x u).val < t ∧ permit G t u x

theorem avoids (t : ℕ) (x : World V) {u v : V} (hu : permit G t u x) (hv : v ∈ oneRows G (seed t x))
    (h : G.Adj v u) : False := by
  obtain ⟨_,hd,he,hn⟩ := mem_filter.mp hv
  have hm : v ∈ highN G u :=
    mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,hd⟩
  rcases hu.2 v hm with h₁|h₂
  · exact hn (mem_filter.mpr ⟨mem_univ _,h₁⟩)
  · have hh : 2 ≤ hits t (G.neighborFinset v) x :=
      h₂.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
    rw [← cnt_seed,he] at hh
    omega

theorem free_count (t : ℕ) (x : World V) :
    (pool G (seed t x)).card + (spare G t x).card + (seed t x).card ≤ Fintype.card V := by
  have sub : spare G t x ⊆ (seed t x)ᶜ := by
    intro u hu
    have := (mem_filter.mp hu).2.1
    simp [seed,this]
  have dis : Disjoint (pool G (seed t x)) (spare G t x) := by
    refine Finset.disjoint_left.mpr fun u hu hb => ?_
    have hp := (mem_filter.mp hb).2.2
    have safe : 3 ≤ G.degree u → 2 ≤ cnt G u (seed t x) := fun h =>
      by rw [cnt_seed]; exact hp.1.resolve_left (by omega)
    rcases mem_union.mp hu with h|h
    · obtain ⟨_,hd,he,_⟩ := mem_filter.mp h
      have := safe hd
      omega
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp h
    rcases mem_insert.mp he with rfl|he
    · obtain ⟨_,hd,he,_⟩ := mem_filter.mp hv
      have := safe hd
      omega
    exact avoids G _ x hp hv ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp he).1)
  rw [← card_union_of_disjoint dis]
  have := card_le_card (union_subset (pool_sub G _) sub)
  have := card_compl_add_card (seed t x)
  omega

theorem spare_bound (t : ℕ) (ht : t ≤ 50) :
    rate t * (∑ u, score G t u) ≤ avg (fun x => ((spare G t x).card:ℝ)) := by
  unfold spare
  simp_rw [← ind_sum,ind_mul]
  rw [avg_sum univ (fun u x => ind ((x u).val < t) * ind (permit G t u x)),mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [avg_below u t ht (fun x => ind (permit G t u x)) (permit_update G t u)]
  exact mul_le_mul_of_nonneg_left (avg_permit G t ht u) (rate_mem ht).1

theorem keeps_one (a : Tag) (x : World V) {R : Finset V}
    (hs : seed a.val x ⊆ R) {v : V} (hd : 3 ≤ G.degree v)
    (hn : 1 ≤ cnt G v R) (hv : v ∉ R) :
    1 ≤ cnt G v (R \ shed G a x) := by
  by_cases h : ∃ u ∈ shed G a x, G.Adj v u
  · obtain ⟨u,hu,hadj⟩ := h
    have hm : v ∈ highN G u :=
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,hd⟩
    have sub := seed_rest G a x hs
    rcases (mem_filter.mp hu).2.2.2 v hm with h1|h2
    · exact False.elim (hv ((mem_sdiff.mp (sub (mem_filter.mpr ⟨mem_univ _,h1⟩))).1))
    have h3 : 2 ≤ hits (a.val+1) (G.neighborFinset v) x :=
      h2.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
    rw [← cnt_seed G v] at h3
    exact (le_trans (by decide : 1 ≤ 2) h3).trans (cnt_mono G v sub)
  refine hn.trans (card_le_card ?_)
  intro u hu
  obtain ⟨hu,ha⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun hb => h ⟨u,hb,ha⟩⟩,ha⟩

end
end WoW389.Batch
