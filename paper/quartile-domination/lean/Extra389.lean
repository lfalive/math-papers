import Parts389
open Finset
namespace WoW389
open Block
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {K R : Finset X} {D P : Finset Y} {E N : X → Finset Y} {b : Y}
variable (m : Mark K R D P E N b)
include m

theorem Mark.extra {c : Y} (hc : Part K R D E {c}) :
    ∃ x ∈ K \ R, c ∈ N x := by
  have hcd := hc.sub (mem_singleton_self _)
  have hn : b ≠ c := fun he => m.out (he.symm ▸ hcd)
  have ha : ∀ x ∈ K, c ∈ E x → x ∈ R := by
    intro x hx he
    by_contra h
    have h1 := hc.closed x (mem_sdiff.mpr ⟨hx,h⟩) (m.fr.pair x hx)
      c he (mem_singleton_self _)
    have := card_le_card h1
    rw [card_singleton,m.fr.pair x hx] at this
    omega
  have hh : ∀ x ∈ K, 2 ≤ (N x ∩ insert b (D.erase c)).card := by
    intro x hx
    by_cases h : c ∈ E x
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((E x).erase c).card by
        rw [card_erase_of_mem h,m.fr.pair x hx]; decide)
      obtain ⟨hy,he⟩ := mem_erase.mp hy
      have hd := m.fr.inside x hx he
      exact pair_hit (m.adj x (ha x hx h)) (m.inc x hx he) (mem_insert_self _ _)
        (mem_insert_of_mem (mem_erase.mpr ⟨hy,hd⟩)) (fun e => m.out (e.symm ▸ hd))
    · have hs : E x ⊆ insert b (D.erase c) := fun y hy =>
        mem_insert_of_mem (mem_erase.mpr ⟨fun e => h (e ▸ hy),m.fr.inside x hx hy⟩)
      exact (m.fr.pair x hx) ▸ card_le_card (subset_inter (m.inc x hx) hs)
  have hb := m.w.replace m.pool m.out hcd hh
  have hbound := card_le_card (show R ⊆ meet K N b from fun x hx =>
    mem_filter.mpr ⟨m.sub hx,m.adj x hx⟩)
  rw [m.four] at hbound
  have hc' := hc.lt
  rw [card_singleton] at hc'
  have hz := m.w.minimal {b,c} (insert_subset m.pool (singleton_subset_iff.mpr (m.w.sub hcd)))
    (by rw [card_pair hn]; omega)
  rw [card_pair hn] at hz
  by_contra! h
  have hs : meet K N c ⊆ covered K N {b,c} := by
    intro x hx
    obtain ⟨hk,hh'⟩ := mem_filter.mp hx
    have hr : x ∈ R := by
      by_contra he
      exact h x (mem_sdiff.mpr ⟨hk,he⟩) hh'
    exact mem_filter.mpr ⟨hk,pair_hit (m.adj x hr) hh' (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) hn⟩
  have := card_le_card hs
  omega

theorem Mark.crossing {U W Q : Finset Y} (hu : Part K R D E U)
    (hw : W.Nonempty) (hq : Q.Nonempty) (hd : Disjoint W Q) (he : W ∪ Q = U) :
    ∃ x ∈ K, ∃ a ∈ W, ∃ v ∈ Q, a ∈ E x ∧ v ∈ E x ∧ E x ⊆ U := by
  have hw' : W ⊆ U := he ▸ subset_union_left
  have hq' : Q ⊆ U := he ▸ subset_union_right
  have hwD := hw'.trans hu.sub
  have hqD := hq'.trans hu.sub
  have cw := card_sdiff_of_subset hwD
  have cq := card_sdiff_of_subset hqD
  have hc := card_union_of_disjoint hd
  rw [he] at hc
  have h1 := card_pos.mpr hw
  have h2 := card_pos.mpr hq
  have h3 := hu.lt
  have hwc := m.w.bound_rows m.fr m.inc (show D \ W ⊆ D from sdiff_subset) (by omega)
  have hqc := m.w.bound_rows m.fr m.inc (show D \ Q ⊆ D from sdiff_subset) (by omega)
  have hz := small_split (K \ R) E hu.closed hu.sub
  rw [← rows_eq_small m.black,← rows_eq_small m.black,← rows_eq_small m.black,
    rows_all m.black] at hz
  have ht := m.partition (D \ U)
  rw [hu.pair] at ht
  have := hu.tree
  have := m.size
  have := m.w.size
  by_contra! bad
  have hs : K ⊆ rows K E (D \ W) ∪ rows K E (D \ Q) := by
    intro x hx
    by_cases h : E x ⊆ D \ W
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    obtain ⟨a,ha,hna⟩ := not_subset.mp h
    have hwa : a ∈ W := by
      by_contra h
      exact hna (mem_sdiff.mpr ⟨m.fr.inside x hx ha,h⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hx,fun v hv =>
      mem_sdiff.mpr ⟨m.fr.inside x hx hv,fun hvq => bad x hx a hwa v hvq ha hv ?_⟩⟩)
    have hne := disjoint_left.mp hd hwa
    have eq : ({a,v} : Finset Y) = E x := eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr hv))
      (by rw [card_pair (show a ≠ v by rintro rfl; contradiction),m.fr.pair x hx])
    rw [← eq]
    exact insert_subset (hw' hwa) (singleton_subset_iff.mpr (hq' hvq))
  have hs' : rows K E (D \ U) ⊆ rows K E (D \ W) ∩ rows K E (D \ Q) := by
    intro x hx
    obtain ⟨hk,hh⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hk,hh.trans (sdiff_subset_sdiff Subset.rfl hw')⟩,
      mem_filter.mpr ⟨hk,hh.trans (sdiff_subset_sdiff Subset.rfl hq')⟩⟩
  have := card_le_card hs
  have := card_le_card hs'
  have := card_union_add_card_inter (rows K E (D \ W)) (rows K E (D \ Q))
  omega
end WoW389
