import Both389
open Finset
namespace WoW389
open Block
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {K R : Finset X} {D P : Finset Y} {E N : X → Finset Y} {b : Y}
variable (m : Mark K R D P E N b)
include m

theorem Mark.absurd_part {c : Y} {U : Finset Y} {x : X}
    (hc : Part K R D E {c}) (hu : Part K R D E U) (hne : c ∉ U)
    (hu' : 2 ≤ U.card) (hle : U.card + 3 ≤ D.card)
    (hx : x ∈ K \ R) (hcx : c ∈ N x) (hs : E x ⊆ U) : False := by
  have hcd := hc.sub (mem_singleton_self _)
  have hn : b ≠ c := fun he => m.out (he.symm ▸ hcd)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (rows R E U).card from by rw [hu.exactone hu']; decide)
  obtain ⟨Z,hz,ht,⟨a,hax,ha⟩,v,hvr,hv⟩ := m.both hu hx hs hr
  let A := rows ((K \ R).erase x) E Z
  let C := R \ rows R E (D \ {c})
  let L := insert b (insert c Z)
  have hzD := hz.trans hu.sub
  have hl : L ⊆ P := insert_subset m.pool
    (insert_subset (m.w.sub hcd) (hzD.trans m.w.sub))
  have lc : L.card = Z.card + 2 := by
    have hcn : c ∉ Z := fun h => hne (hz h)
    have hbn : b ∉ insert c Z := by
      simp only [mem_insert,not_or]
      exact ⟨hn,fun h => m.out (hzD h)⟩
    unfold L
    rw [card_insert_of_notMem hbn,card_insert_of_notMem hcn]
  have lz : Z ⊆ L := (subset_insert c Z).trans (subset_insert _ _)
  have lb : b ∈ L := mem_insert_self _ _
  have cc : c ∈ L := mem_insert_of_mem (mem_insert_self _ _)
  have hb := m.w.minimal L hl (by have := card_le_card hz; omega)
  have hi : insert x A ∪ insert r C ⊆ covered K N L := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · rcases mem_insert.mp h with rfl|h
      · have hk := (mem_sdiff.mp hx).1
        exact mem_filter.mpr ⟨hk,pair_hit hcx (m.inc _ hk hax) cc (lz ha)
          (fun e => hne (e.symm ▸ hz ha))⟩
      · have sub : A ⊆ rows K E Z := filter_subset_filter _
          ((erase_subset _ _).trans sdiff_subset)
        exact cov_mono K N lz (rows_hit m.fr m.inc Z (sub h))
    · rcases mem_insert.mp h with rfl|h
      · have hr' := (mem_filter.mp hr).1
        have hk := m.sub hr'
        exact mem_filter.mpr ⟨hk,pair_hit (m.adj _ hr') (m.inc _ hk hvr) lb (lz hv)
          (fun e => m.out (e.symm ▸ hzD hv))⟩
      · obtain ⟨hr',hh⟩ := mem_sdiff.mp h
        have hk := m.sub hr'
        have he : c ∈ E y := by
          by_contra h
          apply hh
          refine mem_filter.mpr ⟨hr',fun z hzy =>
            mem_sdiff.mpr ⟨m.fr.inside y hk hzy,?_⟩⟩
          intro hz'
          rw [mem_singleton] at hz'
          exact h (hz' ▸ hzy)
        exact mem_filter.mpr ⟨hk,pair_hit (m.adj y hr') (m.inc y hk he) lb cc hn⟩
  have hdis : Disjoint (insert x A) (insert r C) := by
    apply (show Disjoint (K \ R) R from disjoint_sdiff_self_left).mono
    · exact insert_subset hx ((filter_subset _ _).trans (erase_subset _ _))
    · exact insert_subset (mem_filter.mp hr).1 sdiff_subset
  have hxr : x ∉ A := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hrc : r ∉ C := by
    intro he
    apply (mem_sdiff.mp he).2
    refine mem_filter.mpr ⟨(mem_filter.mp hr).1,fun z hz' =>
      mem_sdiff.mpr ⟨m.fr.inside _ (m.sub (mem_filter.mp hr).1) hz',?_⟩⟩
    intro h
    rw [mem_singleton] at h
    exact hne (h ▸ (mem_filter.mp hr).2 hz')
  have hcc : C.card = 2 := by
    unfold C
    rw [card_sdiff_of_subset (show rows R E (D \ {c}) ⊆ R from filter_subset _ _),hc.pair,m.four]
  have hle' := (card_le_card hi).trans hb
  rw [card_union_of_disjoint hdis,card_insert_of_notMem hxr,card_insert_of_notMem hrc,hcc] at hle'
  unfold A at hle'
  omega

theorem Mark.impossible : False := by
  obtain ⟨U,V,c,hu,hv,hc,hd,cu,cv,he,au,av⟩ := m.sort_parts
  obtain ⟨x,hx,hcx⟩ := m.extra hc
  have htot : D.card = U.card + V.card + 1 := by
    have h1 : Disjoint (U ∪ V) {c} := disjoint_singleton_right.mpr
      (by simp [cu,cv])
    rw [← he,card_union_of_disjoint h1,card_union_of_disjoint hd,card_singleton]
  have hh := m.black.pair x hx
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (E x).card by omega)
  have hd' := m.black.inside x hx ha
  rw [← he,mem_union,mem_union,mem_singleton] at hd'
  rcases hd' with (h|h)|h
  · exact m.absurd_part hc hu cu au (by omega) hx hcx (hu.closed x hx hh a ha h)
  · exact m.absurd_part hc hv cv av (by omega) hx hcx (hv.closed x hx hh a ha h)
  · have := card_le_card (hc.closed x hx hh a ha (mem_singleton.mpr h))
    rw [card_singleton] at this
    omega

omit m in
theorem Witness.three (w : Witness K D P N) (hp : b ∈ P) (h : b ∉ D) :
    (meet K N b).card ≤ 3 := by
  by_contra! he
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq (show 4 ≤ (meet K N b).card from he)
  obtain ⟨F,hf,hh⟩ := w.frame
  exact (show Mark K R D P F N b from
    ⟨w,hf,hh,h,hp,hr.trans (filter_subset _ _),hc,fun x hx => (mem_filter.mp (hr hx)).2⟩).impossible

end WoW389
#print axioms WoW389.Witness.three
