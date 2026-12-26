import Red389
open Finset
namespace WoW389
open Block
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {K R : Finset X} {D P : Finset Y} {E N : X → Finset Y} {b : Y}

structure Part (K R : Finset X) (D : Finset Y) (E : X → Finset Y) (U : Finset Y) : Prop where
  sub : U ⊆ D
  closed : shut (K \ R) E U
  tree : (rows (K \ R) E U).card + 1 = U.card
  lt : U.card + 2 ≤ D.card
  internal : (rows R E U).card ≤ 1
  exactone : 2 ≤ U.card → (rows R E U).card = 1
  pair : (rows R E (D \ U)).card = 2

variable (m : Mark K R D P E N b)
include m

theorem Mark.part {U : Finset Y} (hs : U ⊆ D) (h : U.card+2 ≤ D.card)
    (hcl : shut (K \ R) E U) (he : (rows (K \ R) E U).card+1=U.card) :
    Part K R D E U := by
  have z := m.internal hs (by omega) hcl he
  exact ⟨hs,hcl,he,h,z.1,z.2.1,z.2.2 h⟩

theorem Mark.parts :
    ∃ U V W, Part K R D E U ∧ Part K R D E V ∧ Part K R D E W ∧
      Disjoint U V ∧ Disjoint U W ∧ Disjoint V W ∧ U ∪ V ∪ W = D := by
  have hz := m.size
  have h := frame_shut m.black
  have ha := rows_all m.black
  obtain ⟨U,hU,cU,kU,eU⟩ := tree_split m.black h (by rw [ha]; omega)
  have cA := shut_diff _ _ h cU
  rw [ha] at eU
  have h₁ := card_sdiff_of_subset hU
  obtain ⟨V,hV,cV,kV,eV⟩ := tree_split m.black cA (by omega)
  let W := (D \ U) \ V
  have h₂ : W.card = (D \ U).card - V.card := card_sdiff_of_subset hV
  have hle := card_le_card hV
  have hw : W ⊆ D \ U := sdiff_subset
  have kW : (rows (K \ R) E W).card + 1 = W.card := by
    unfold W at *; omega
  have cW := shut_diff _ _ cA cV
  have uv : Disjoint U V := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (hV b)).2 a
  have uw : Disjoint U W := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (hw b)).2 a
  have vw : Disjoint V W := disjoint_sdiff_self_right
  refine ⟨U,V,W,m.part hU (by omega) cU kU,
    m.part (hV.trans sdiff_subset) (by omega) cV kV,
    m.part (hw.trans sdiff_subset) (by omega) cW kW,uv,uw,vw,?_⟩
  ext x
  have hx := @hU x
  have hy := @hV x
  simp only [W,mem_union,mem_sdiff] at hy ⊢
  tauto

theorem Mark.large_part {U : Finset Y} (_hU : Part K R D E U) (h : (rows R E U).card = 1) :
    2 ≤ U.card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (rows R E U).card by omega)
  obtain ⟨hx,hsub⟩ := mem_filter.mp hx
  rw [← m.fr.pair x (m.sub hx)]
  exact card_le_card hsub

theorem Mark.sort_parts :
    ∃ U V c, Part K R D E U ∧ Part K R D E V ∧ Part K R D E {c} ∧
      Disjoint U V ∧ c ∉ U ∧ c ∉ V ∧ U ∪ V ∪ {c} = D ∧ 2 ≤ U.card ∧ 2 ≤ V.card := by
  have finish : ∀ (U V W : Finset Y), Part K R D E U → Part K R D E V →
      Part K R D E W → Disjoint U V → Disjoint U W → Disjoint V W →
      U ∪ V ∪ W = D → (rows R E U).card = 1 → (rows R E V).card = 1 →
      (rows R E W).card = 0 →
      ∃ U V c, Part K R D E U ∧ Part K R D E V ∧ Part K R D E {c} ∧
        Disjoint U V ∧ c ∉ U ∧ c ∉ V ∧ U ∪ V ∪ {c} = D ∧ 2 ≤ U.card ∧ 2 ≤ V.card := by
    intro U V W u v w uv uw vw e hu hv hw
    have hw' : W.card = 1 := by
      have := w.tree
      have := w.exactone
      by_cases hh : 2 ≤ W.card
      · have := w.exactone hh; omega
      · omega
    obtain ⟨c,hc⟩ := card_eq_one.mp hw'
    subst W
    exact ⟨U,V,c,u,v,w,uv,disjoint_singleton_right.mp uw,disjoint_singleton_right.mp vw,
      e,m.large_part u hu,m.large_part v hv⟩
  obtain ⟨U,V,W,u,v,w,uv,uw,vw,e⟩ := m.parts
  have ht := red_tally (m.fr.restrict m.sub) uv uw vw e
  rw [u.pair,v.pair,w.pair,m.four] at ht
  have hu := u.internal
  have hv := v.internal
  have hw := w.internal
  by_cases x : (rows R E W).card = 0
  · exact finish U V W u v w uv uw vw e (by omega) (by omega) x
  by_cases y : (rows R E V).card = 0
  · exact finish U W V u w v uw uv vw.symm (by rw [← e]; ac_rfl) (by omega) (by omega) y
  exact finish V W U v w u vw uv.symm uw.symm (by rw [← e]; ac_rfl) (by omega) (by omega) (by omega)
end WoW389
