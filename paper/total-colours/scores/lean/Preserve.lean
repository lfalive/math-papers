import Shift
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {D : Mat V}
set_option maxHeartbeats 1700000
namespace Circuit
variable (C : Circuit D)

lemma other {i : ℕ} (hi : i < C.m) {y : V} (hx : y ≠ C.p i)
    (hn : y ≠ C.p (nxt C.m i)) (hp : y ≠ C.p (prv C.m i)) :
    C.fixup (C.p i) y = D (C.p i) y ∧ C.fixup y (C.p i) = D y (C.p i) := by
  have h : ¬C.link (C.p i) y := by
    rintro ⟨j,hj,he,rfl⟩
    exact hn (congrArg (fun l => C.p (nxt C.m l)) (C.inj hj hi he))
  have k : ¬C.link y (C.p i) := by
    rintro ⟨j,hj,rfl,he⟩
    have he' := C.inj (C.nxt_lt hj) hi he
    rw [←he',C.pn hj] at hp
    exact hp rfl
  simp [fixup,h,k,hx,hx.symm]

lemma outside {x : V} (hx : ¬∃ i < C.m, C.p i = x) (y : V) :
    C.fixup x y = D x y ∧ C.fixup y x = D y x := by
  have h : ¬C.link x y := fun ⟨i,hi,hp,_⟩ => hx ⟨i,hi,hp⟩
  have k : ¬C.link y x := fun ⟨i,hi,_,hp⟩ => hx ⟨_,C.nxt_lt hi,hp⟩
  have hn : x ≠ C.p 0 := fun e => hx ⟨0,C.pos,e.symm⟩
  by_cases e : x=y
  · subst y
    simp [fixup,diag,hn]
  · simp [fixup,h,k,e,Ne.symm e]

lemma three [Fintype V] {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (f g : V → ℕ) (h : f x + f y + f z = g x + g y + g z)
    (k : ∀ w, w ≠ x → w ≠ y → w ≠ z → f w = g w) : ∑ i, f i = ∑ i, g i := by
  let s : Finset V := {x,y,z}
  rw [←sum_add_sum_compl s f,←sum_add_sum_compl s g]
  congr 1
  · simpa [s,hxy,hxz,hyz,add_assoc] using h
  · refine sum_congr rfl fun w hw => ?_
    simp [s] at hw
    exact k w hw.1 hw.2.1 hw.2.2

lemma preserve [Fintype V] (x : V) :
    row C.fixup x = row D x ∧ col C.fixup x = col D x := by
  simp only [row_eq,col_eq]
  by_cases h : ∃ i < C.m, C.p i = x
  · obtain ⟨i,hi,rfl⟩ := h
    have hn := C.link_n hi
    have hp := C.link_p hi
    have hnp : C.p (nxt C.m i) ≠ C.p (prv C.m i) := by
      intro e
      rw [e] at hn
      exact C.anti hn hp
    have hd : C.fixup (C.p i) (C.p i) = C.diag (C.p i) := by simp [fixup]
    have hs := C.balance hi
    constructor
    · apply three (C.unequal hn) (C.unequal hp).symm hnp
      · rw [hd,(C.along hn).1,(C.along hp).2]
        simpa [tick,(C.edge hi).1,(C.incoming hi).2] using hs
      · exact fun _ h1 h2 h3 => congrArg tick (C.other hi h1 h2 h3).1
    · apply three (C.unequal hn) (C.unequal hp).symm hnp
      · rw [hd,(C.along hn).2,(C.along hp).1]
        simpa [tick,(C.edge hi).2,(C.incoming hi).1] using hs
      · exact fun _ h1 h2 h3 => congrArg tick (C.other hi h1 h2 h3).2
  · constructor
    · exact sum_congr rfl fun y _ => congrArg tick (C.outside h y).1
    · exact sum_congr rfl fun y _ => congrArg tick (C.outside h y).2

#print axioms preserve
end Circuit
end
end FixedTotals
