import Five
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
variable {a b c d : V}

lemma common_touch (hs : StateCut G p P W) (hc : GoodCut G p) (ho : Optimal G p)
    (hu : pointed K O P W u w) (hv : pointed K O P W v w) (he : (K).Adj u v)
    (hw : 1 ≤ dg K w) (hy : y ∈ P) (huy : u ≠ y) (hvy : v ≠ y) (hy1 : (O).Adj y w)
    (ha : closedAt K O W u x) (hb : closedAt K O W v x) (hxw : x ≠ w) :
    (K).Adj w x := by
  by_contra hn
  have hnx : x ∉ W := fun h => he.ne ((hs.used _ h).2.2.2 _ hu.1 _ hv.1 ha.1 hb.1)
  have hdx : dg K x=dg O x := le_antisymm (hc.half x) (le_of_not_gt
    (fun ht => ha.2 (room_mem.mpr ⟨ha.1,ht,hnx⟩)))
  have hu1 := (pointed_data hu).1
  have hv1 := (pointed_data hv).1
  exact five_flip hc ho (hs.one hu.1) (hs.one hv.1) (hs.one hy)
    (hs.zero hc hu.1 hu1) (hs.zero hc hu.1 ha.1) huy hvy hxw.symm he hn
    hu1 ha.1 hv1 hb.1 hy1
    (hs.wing hc hu.1 ha.1 (closed_value hc ha))
    (hs.wing hc hv.1 hb.1 (closed_value hc hb)) (hs.pos hy) hw hdx

lemma apart (hs : StateCut G p P W) (hc : GoodCut G p) (ho : Optimal G p)
    (hu : pointed K O P W u w) (hv : pointed K O P W v w) (he : (K).Adj u v)
    (hw : 1 ≤ dg K w) (hy : y ∈ P) (huy : u ≠ y) (hvy : v ≠ y) (hy1 : (O).Adj y w)
    (ha : SidePair K O W u w a b) (hb : SidePair K O W v w c d) :
    a ≠ c := by
  rintro rfl
  have hwa := common_touch hs hc ho hu hv he hw hy huy hvy hy1 ha.first hb.first ha.aw
  have hbd : b=d := by
    by_contra hn
    have hk : dg K a ≤ 2 := (Nat.le_add_right _ _).trans (hs.base hc a)
    exact at_most_two hk ha.adjacent hb.adjacent hwa.symm hn ha.bw hb.bw
  subst d
  have hwb := common_touch hs hc ho hu hv he hw hy huy hvy hy1 ha.second hb.second ha.bw
  exact ha.adjacent.ne (sole (hs.wide hc hu hw).1.le hwa hwb)

lemma trigger_child (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : pointed K O P W u w) (he : (K).Adj u v)
    (hq : Q ⊆ P) (h1 : u ∉ Q) (h2 : v ∉ Q) (ha : SidePair K O W u w a b) :
    trigger G p P W Q w a := by
  have hu1 := hs.one hu.1
  have ha0 := hs.zero hc hu.1 ha.first.1
  refine ⟨ha0,visible p hu.1 ha.first.1,?_,hs.save hc ha.adjacent (visible p hu.1 ha.second.1),
    closed_value hc ha.first,u,hu.1,h1,(pointed_data hu).1,ha.first.1,v,he,h2⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,ha0,?_⟩
  rintro ⟨z,hz,hza⟩
  have hh : closedAt K O W z a := by
    refine ⟨hza,fun h => ?_⟩
    exact ha.first.2 (room_mem.mpr ⟨ha.first.1,(room_mem.mp h).2⟩)
  have hn : u ≠ z := by rintro rfl;exact h1 hz
  have ht := closed_same_edge hc hs hu.1 (hq hz) ha.first hh hn
  exact h2 ((sole (hc.small u hu1) ht he) ▸ hz)

theorem four_children (hs : StateCut G p P W) (hc : GoodCut G p) (ho : Optimal G p)
    (hu : pointed K O P W u w) (hv : pointed K O P W v w) (he : (K).Adj u v)
    (hw : 1 ≤ dg K w) (hq : Q ⊆ P) (h1 : u ∉ Q) (h2 : v ∉ Q)
    (hy : claimsAt O Q w) :
    ∃ T : Finset V, T.card=4 ∧ ∀ x ∈ T, trigger G p P W Q w x := by
  obtain ⟨y,hq',hy1⟩ := hy
  have huy : u ≠ y := by rintro rfl;exact h1 hq'
  have hvy : v ≠ y := by rintro rfl;exact h2 hq'
  obtain ⟨a,b,ha⟩ := hs.pair hc hu
  obtain ⟨c,d,hb⟩ := hs.pair hc hv
  have h1' := apart hs hc ho hu hv he hw (hq hq') huy hvy hy1 ha hb
  have h2' := apart hs hc ho hu hv he hw (hq hq') huy hvy hy1 ha hb.rev
  have h3' := apart hs hc ho hu hv he hw (hq hq') huy hvy hy1 ha.rev hb
  have h4' := apart hs hc ho hu hv he hw (hq hq') huy hvy hy1 ha.rev hb.rev
  refine ⟨{a,b,c,d},by simp [ha.adjacent.ne,hb.adjacent.ne,h1',h2',h3',h4'],?_⟩
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact trigger_child hs hc hu he hq h1 h2 ha
  · exact trigger_child hs hc hu he hq h1 h2 ha.rev
  · exact trigger_child hs hc hv he.symm hq h2 h1 hb
  exact trigger_child hs hc hv he.symm hq h2 h1 hb.rev

#print axioms common_touch
#print axioms trigger_child
#print axioms four_children
end
end ClackyTLIR.Split
