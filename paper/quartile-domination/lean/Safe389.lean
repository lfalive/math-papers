import Position389

/-! Domination after simultaneous exchanges. -/
open Finset SimpleGraph
namespace WoW389.Tree
noncomputable section
open Pri
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V) {W : Finset (Finset V)} {v : V}

theorem kept {u : V} (hu : u ∈ X) (hw : part G X u ∉ W) : u ∈ finalSet G X W :=
  mem_union_left _ (mem_union_left _
    (mem_sdiff.mpr ⟨hu,fun h => hw (mem_filter.mp h).2⟩))

theorem removed (hv : v ∉ finalSet G X W) (hx : v ∈ X) : part G X v ∈ W :=
  Classical.byContradiction fun h => hv (kept G X hx h)

theorem patched {C : Finset V} (hw : C ∈ W) {e : V} (he : e ∈ branches G X C) :
    e ∈ finalSet G X W := by
  obtain ⟨h,h'⟩ := mem_filter.mp he
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,h'.symm ▸ hw⟩))

theorem outside_row (hw : W ⊆ active G X) (hv : v ∉ finalSet G X W)
    (hr : v ∉ rows G X) : 2 ≤ cnt G v (finalSet G X W) := by
  have hx : v ∉ X := by
    intro h
    have h' := (mem_filter.mp (hw (removed G X hv h))).2.2.2 (part_self G X h)
    exact hr (mem_union_left _ h')
  have he : v ∈ links G X := by
    have h1 : ¬cnt G v X ≤ 1 := fun h =>
      hv (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hx,h⟩))
    have h2 : ¬3 ≤ cnt G v X := fun h =>
      hr (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hx,h⟩))
    exact mem_filter.mpr ⟨mem_compl.mpr hx,by omega⟩
  have hk : host G X v ∉ W := fun h =>
    hv (patched G X h (mem_filter.mpr ⟨he,rfl⟩))
  rw [← (is_link G X he).2]
  apply card_le_card
  intro u hu
  obtain ⟨h,h'⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨kept G X h (by rw [← host_eq G X he hu]; exact hk),h'⟩

theorem fiber_sub (hv : v ∉ finalSet G X W) {C : Finset V} (hw : C ∉ W) :
    fiber G X v C ⊆ (finalSet G X W).filter (G.Adj v) := by
  intro u hu
  obtain ⟨h,h'⟩ := mem_filter.mp hu
  obtain ⟨hx,ha⟩ := slots_case G X v h
  have hs := kept G X hx (by rw [h']; exact hw)
  exact mem_filter.mpr ⟨hs,ha.resolve_left (fun e => hv (e ▸ hs))⟩

theorem unforced (hv : v ∉ finalSet G X W) (hn : cnt G v (finalSet G X W) ≤ 1)
    {C : Finset V} (hc : C ∈ buckets G X v) (hw : C ∉ W) :
    size G X v C = 1 ∧ C ∉ force G X v := by
  have h1 := fiber_sub G X hv hw
  refine ⟨le_antisymm ((card_le_card h1).trans hn) (bucket_part G X hc).2,?_⟩
  unfold force
  by_cases hx : v ∈ X
  · rw [ite_eq_left hx]
    have h := removed G X hv hx
    have hb := own_bucket G X hx
    split
    next => exact fun e => hw ((mem_singleton.mp e).symm ▸ h)
    next hz =>
      have h2 := (bucket_part G X hb).2
      have h3 := size_le_card G X hb
      obtain ⟨e,he,hve⟩ := incident G X (bucket_part G X hb).1 (by omega) (part_self G X hx)
      obtain ⟨u,hu⟩ := card_pos.mp (bucket_part G X hc).2
      have h4 := card_le_one.mp hn u (h1 hu) e (mem_filter.mpr ⟨patched G X h he,hve⟩)
      have hu' := (slots_case G X _ (mem_filter.mp hu).1).1
      exact False.elim ((is_link G X (mem_filter.mp he).1).1 (h4 ▸ hu'))
  · simp [hx]

theorem within_row (hw : W ⊆ active G X) (hv : v ∉ finalSet G X W) (hr : v ∈ rows G X)
    (h : ∀ z ∈ small G X, (request G X z).Enough W) : 2 ≤ cnt G v (finalSet G X W) := by
  by_contra! hh
  have hn : cnt G v (finalSet G X W) ≤ 1 := by omega
  have hs : v ∈ small G X := by
    refine mem_filter.mpr ⟨hr,?_⟩
    intro C hc
    by_cases hC : C ∈ W
    · exact (size_le_card G X hc).trans (mem_filter.mp (hw hC)).2.1
    · rw [(unforced G X hv hn hc hC).1]
      decide
  rcases h v hs with h1|h2
  · obtain ⟨C,hC⟩ := card_pos.mp h1
    obtain ⟨hC,hC'⟩ := mem_sdiff.mp hC
    obtain ⟨hb,hb'⟩ := (Row.in_strong _ _ _).mp hC
    obtain ⟨hc,hc'⟩ := unforced G X hv hn hb hC'
    exact hc' (hb'.resolve_left (not_not.mpr hc))
  · obtain ⟨C,hC,D,hD,hne⟩ := one_lt_card.mp h2
    obtain ⟨hC,hC'⟩ := mem_sdiff.mp hC
    obtain ⟨hD,hD'⟩ := mem_sdiff.mp hD
    obtain ⟨u,hu⟩ := card_pos.mp (bucket_part G X (Row.in_weak _ _ _ hC).1).2
    obtain ⟨z,hz⟩ := card_pos.mp (bucket_part G X (Row.in_weak _ _ _ hD).1).2
    have e := card_le_one.mp hn u (fiber_sub G X hv hC' hu) z (fiber_sub G X hv hD' hz)
    subst z
    exact hne ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hz).2)

theorem dominates_final (hw : W ⊆ active G X)
    (h : ∀ z ∈ small G X, (request G X z).Enough W) : dominates G (finalSet G X W) := by
  intro v hv
  by_cases hr : v ∈ rows G X
  · exact within_row G X hw hv hr h
  · exact outside_row G X hw hv hr

#print axioms dominates_final
end
end WoW389.Tree
