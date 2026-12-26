import StarTest
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


variable {a b c d : V}

def closedAt (K O : SimpleGraph V) (W : Finset V) (u x : V) :=
  O.Adj u x ∧ x ∉ room K O W u

structure SidePair (K O : SimpleGraph V) (W : Finset V) (u w a b : V) : Prop where
  first : closedAt K O W u a
  second : closedAt K O W u b
  adjacent : K.Adj a b
  aw : a ≠ w
  bw : b ≠ w

variable {G : SimpleGraph V} {p : V → ℕ}
local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G
variable {P W Q : Finset V} {u v w x y z : V}

lemma SidePair.rev (h : SidePair K O W u w a b) : SidePair K O W u w b a :=
  ⟨h.second,h.first,h.adjacent.symm,h.bw,h.aw⟩

lemma closed_value (hc : GoodCut G p) (hx : closedAt K O W u x) : delta K O W x=0 :=
  cold_zero hc hx.1 hx.2

lemma closed_same_edge (hc : GoodCut G p) (hs : StateCut G p P W) (hu : u ∈ P)
    (hv : v ∈ P) (ha : closedAt K O W u x) (hb : closedAt K O W v x)
    (hn : u ≠ v) : (K).Adj u v := by
  by_cases h : x ∈ W
  · exact (hn ((hs.used _ h).2.2.2 _ hu _ hv ha.1 hb.1)).elim
  have he : dg K x=dg O x :=
    le_antisymm (hc.half x) (le_of_not_gt (fun ht => ha.2 (room_mem.mpr ⟨ha.1,ht,h⟩)))
  have h2 : 2 ≤ dg K x := by
    by_contra! hm
    exact hn (sole (show dg O x ≤ 1 by omega) ha.1.symm hb.1.symm)
  exact (hc.shared _ _ _ (hs.one hu) (hs.one hv) (hs.pos hu) (hs.pos hv)
    ha.1 hb.1 h2).resolve_left hn

lemma StateCut.pair (hs : StateCut G p P W) (hc : GoodCut G p) (hu : pointed K O P W u w) :
    ∃ a b, SidePair K O W u w a b := by
  have hw := (pointed_data hu).1
  let X := ((O).neighborFinset u).erase w
  have he : X.card+1=dg O u := by
    have hh := ((O).mem_neighborFinset _ _).mpr hw
    unfold X
    rw [card_erase_add_one hh,card_neighborFinset_eq_degree,dg_eq]
  have cl (i) (hi : i ∈ X) : closedAt K O W u i :=
    ⟨((O).mem_neighborFinset _ _).mp (mem_erase.mp hi).2, by
      rw [hu.2,mem_singleton]; exact (mem_erase.mp hi).1⟩
  have h1 := hc.strict u (hs.one hu.1)
  have h2 := hs.pos hu.1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
  have ht := hs.wing hc hu.1 (cl i hi).1 (closed_value hc (cl i hi))
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (show 1 < X.card by omega)
  refine ⟨a,b,cl a ha,cl b hb,?_,(mem_erase.mp ha).1,(mem_erase.mp hb).1⟩
  by_contra h
  have hh := hs.two_neighbors hc hu.1 (cl a ha).1 (cl b hb).1 hn h
  rw [closed_value hc (cl a ha),closed_value hc (cl b hb)] at hh
  omega

lemma StateCut.wide (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : pointed K O P W u w) (hk : 1 ≤ dg K w) : dg K w=1 ∧ dg O w=3 := by
  obtain ⟨hw,hf,hn⟩ := pointed_data hu
  have hh := hc.four w
  have hw1 : dg K w ≤ 1 := by unfold free at hf;omega
  obtain ⟨a,b,h⟩ := hs.pair hc hu
  have hex : ∃ x, closedAt K O W u x ∧ x ≠ w ∧ ¬ (K).Adj x w := by
    by_cases ha : (K).Adj a w
    · exact ⟨b,h.second,h.bw,fun hb => h.adjacent.ne (sole hw1 ha.symm hb.symm)⟩
    exact ⟨a,h.first,h.aw,ha⟩
  obtain ⟨x,hx,hne,hna⟩ := hex
  have hc' := hs.two_neighbors hc hu.1 hx.1 hw hne hna
  rw [closed_value hc hx,delta,ite_eq_right hn] at hc'
  omega

#print axioms closed_same_edge
#print axioms StateCut.pair
#print axioms StateCut.wide
end
end ClackyTLIR.Split
