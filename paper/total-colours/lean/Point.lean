import Load
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable {G : SimpleGraph V} {p : V → ℕ}
local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G
variable {P W Q : Finset V} {u v w x y z : V}

lemma StateCut.one (hs : StateCut G p P W) (hu : u ∈ P) : p u=1 :=
  (hs.live u hu).1

lemma StateCut.mate (hs : StateCut G p P W) (hu : u ∈ P) :
    ∃ v ∈ P, (K).Adj u v := (hs.live u hu).2.1

lemma StateCut.pos (hs : StateCut G p P W) (hu : u ∈ P) : 1 ≤ dg K u := by
  obtain ⟨v,_,he⟩ := hs.mate hu
  exact dg_pos_of_adj he

lemma StateCut.zero (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : u ∈ P) (he : (O).Adj u w) : p w=0 := by
  have h : p u ≠ p w := he.2.1
  have := hc.bits w;have := hs.one hu;omega

lemma StateCut.unused (hs : StateCut G p P W) (hu : u ∈ P) : u ∉ W := by
  intro h
  have := (hs.used _ h).1
  have := hs.one hu
  omega

lemma StateCut.toll_zero (hs : StateCut G p P W) (hu : u ∈ P) (S : Finset V) :
    toll K (hidden O p S) W u = 0 := by
  have he : (K).neighborFinset u ∩ hidden O p S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := ((K).mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    exact active_visible O S (h.2.1.symm.trans (hs.one hu)) (mem_inter.mp hx).2
  simp [toll,he,hs.unused hu]

lemma StateCut.pay (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : u ∈ P) : delta K O W u ≤ 2 := by
  have := hc.four u;have := hs.pos hu
  rw [delta,ite_eq_right (hs.unused hu)]
  omega

lemma StateCut.base (hs : StateCut G p P W) (hc : GoodCut G p) (x : V) :
    dg K x + (if x ∈ W then 1 else 0) ≤ 2 := by
  by_cases hx : x ∈ W
  · simp [(hs.used _ hx).2.1,hx]
  rw [ite_eq_right hx]
  have := hc.half x
  have := hc.four x
  omega

lemma StateCut.two (hs : StateCut G p P W) (hc : GoodCut G p) (x : V) :
    toll K (hidden O p P) W x ≤ 2 :=
  (toll_base _ _ _ _).trans (hs.base hc x)

lemma StateCut.save (hs : StateCut G p P W) (hc : GoodCut G p)
    (h : (K).Adj x y) (hy : y ∉ hidden O p P) :
    toll K (hidden O p P) W x ≤ 1 := by
  have hh := (toll_save W h hy).trans (hs.base hc x)
  omega

lemma cold_zero (hc : GoodCut G p)
    (he : (O).Adj u x) (hx : x ∉ room K O W u) : delta K O W x=0 := by
  by_cases h : x ∈ W
  · simp [delta,h]
  have hh : ¬free K O x := fun hf => hx (room_mem.mpr ⟨he,hf,h⟩)
  have hl : dg K x = dg O x := le_antisymm (hc.half x) (le_of_not_gt hh)
  simp [delta,hl]

lemma free_toll {D : Finset V}
    (hf : free K O w) (hn : w ∉ W) (hd : dg K w + dg O w ≤ 4) :
    toll K D W w ≤ 1 := by
  have h := toll_base K D W w
  unfold free at hf
  rw [ite_eq_right hn] at h
  omega

lemma StateCut.forbid (hs : StateCut G p P W) {s : Finset V} (hu : u ∈ P) (he : (K).Adj u v)
    (h : dg K u ≤ 1) (ha : ∀ i ∈ s, p i=1 → i ∈ Q) (hv : v ∉ Q) :
    ∀ i ∈ s, ¬ (K).Adj u i := by
  intro i hi e
  have e1 : i=v := sole h e he
  subst i
  exact hv (ha v hi (he.2.1.symm.trans (hs.one hu)))

#print axioms StateCut.toll_zero
#print axioms StateCut.save
#print axioms cold_zero
end
end ClackyTLIR.Split
