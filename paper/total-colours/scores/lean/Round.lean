import Directed
import Preserve
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000

def singles (D : Mat V) := (univ : Finset (V × V)).filter fun p => single D p.1 p.2

variable {D A : Mat V} {c : V → ℕ}

lemma Circuit.shrink (C : Circuit D) : (singles C.fixup).card < (singles D).card := by
  apply card_lt_card
  constructor
  · rintro ⟨x,y⟩ hx
    have h : single C.fixup x y := (mem_filter.mp hx).2
    have hxy : x ≠ y := by
      rintro rfl
      exact h.2 h.1
    have hf : C.fixup x y ≠ C.fixup y x := fun e => h.2 (e ▸ h.1)
    have hn : ¬C.link x y := by
      intro g
      exact hf ((C.along g).1.trans (C.along g).2.symm)
    have hp : ¬C.link y x := by
      intro g
      exact hf ((C.along g).2.trans (C.along g).1.symm)
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change single D x y
    simpa [single,fixup,hxy,hxy.symm,hn,hp] using h
  · intro hs
    have hk := C.edge C.pos
    let p := (C.p 0,C.p (nxt C.m 0))
    have hh : single C.fixup (C.p 0) (C.p (nxt C.m 0)) :=
      (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ p,hk⟩))).2
    have e := C.along (C.link_n C.pos)
    exact hh.2 (e.2.symm ▸ (show C.on (C.p 0) from e.1 ▸ hh.1))

lemma Circuit.fits (C : Circuit D) (hs : Paired A) (hl : ∀ v, A v v)
    (hd : Fits A D c) : Fits A C.fixup c := by
  refine ⟨?_,(funext fun x => (C.preserve x).1).trans hd.2.1,
    (funext fun x => (C.preserve x).2).trans hd.2.2⟩
  intro i j h
  unfold Circuit.fixup at h
  split at h
  · subst j
    exact hl i
  · split at h
    · rename_i he
      exact hd.1 (C.link_s he).1
    · split at h
      · rename_i he
        exact hs (hd.1 (C.link_s he).1)
      · exact hd.1 h

theorem symmetrize (hs : Paired A) (hl : ∀ v, A v v)
    (hd : ∃ D, Fits A D c) : ∃ D, Fits A D c ∧ Paired D := by
  have hh : ∃ n, ∃ D, Fits A D c ∧ (singles D).card = n := by
    obtain ⟨D,hD⟩ := hd
    exact ⟨_,D,hD,rfl⟩
  obtain ⟨D,hD,hc⟩ := Nat.find_spec hh
  refine ⟨D,hD,?_⟩
  by_contra hn
  obtain ⟨C⟩ := hasCircuit (hD.2.1.trans hD.2.2.symm) hn
  exact Nat.find_min hh (C.shrink.trans_eq hc) ⟨C.fixup,C.fits hs hl hD,rfl⟩

lemma cut_le (hs : Paired A) (h : Cuts A c) (i : V) : c i ≤ col A i := by
  have hh := h {i} ∅
  simp only [sum_singleton,sum_empty,zero_add,compl_empty] at hh
  rw [area_swap A hs,area] at hh
  simpa [col_eq] using hh

theorem withLoops_iff (hs : Paired A) (hl : ∀ v, A v v) :
    (∃ D, Fits A D c ∧ Paired D) ↔ Cuts A c := by
  constructor
  · exact fun ⟨_,hd,_⟩ => fits_cut hd
  · exact fun h => symmetrize hs hl (directed _ _ (cut_le hs h) h)

#print axioms withLoops_iff
end
end FixedTotals
