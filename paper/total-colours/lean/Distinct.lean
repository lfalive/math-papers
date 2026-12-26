import Conflict
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


lemma at_most_two {R : SimpleGraph V} {a b c d : V}
    (h : dg R a ≤ 2) (hb : R.Adj a b) (hc : R.Adj a c) (hd : R.Adj a d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have sub : ({b,c,d} : Finset V) ⊆ R.neighborFinset a := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_neighborFinset]
    rcases hi with rfl|rfl|rfl
    · exact hb
    · exact hc
    exact hd
  have := card_le_card sub
  rw [show ({b,c,d} : Finset V).card=3 by simp [hbc,hbd,hcd],
    card_neighborFinset_eq_degree,←dg_eq] at this
  omega

variable {G : SimpleGraph V} {p : V → ℕ}
local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G
variable {P W Q : Finset V} {u v w x y z : V}
variable {a b c d : V}

lemma StateCut.no_two (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : pointed K O P W u w) (hv : pointed K O P W v w)
    (hw : 1 ≤ dg K w) (huv : u ≠ v) (he : ¬(K).Adj u v)
    (hf : SidePair K O W u w a b) (hg : SidePair K O W v w c d)
    (hcw : ¬(K).Adj c w) (hdw : ¬(K).Adj d w) : False := by
  have hw1 := (hs.wide hc hu hw).1
  obtain ⟨x,y,hx,hxw⟩ : ∃ x y, SidePair K O W u w x y ∧ ¬(K).Adj x w := by
    by_cases ha : (K).Adj a w
    · exact ⟨b,a,hf.rev,fun hb => hf.adjacent.ne (sole hw1.le ha.symm hb.symm)⟩
    exact ⟨a,b,hf,ha⟩
  have separate {i j} (hi : closedAt K O W u i) (hj : closedAt K O W v j) : i ≠ j := by
    rintro rfl
    exact he (closed_same_edge hc hs hu.1 hv.1 hi hj huv)
  obtain ⟨z,t,hz,hzw,hxz⟩ :
      ∃ z t, SidePair K O W v w z t ∧ ¬(K).Adj z w ∧ ¬(K).Adj x z := by
    by_cases ha : (K).Adj x c
    · refine ⟨d,c,hg.rev,hdw,fun hd => ?_⟩
      have hk : dg K x ≤ 2 := by have := hc.half x;have := hc.four x;omega
      exact at_most_two hk hx.adjacent ha hd (separate hx.second hg.first)
        (separate hx.second hg.second) hg.adjacent.ne
    exact ⟨c,d,hg,hcw,ha⟩
  exact no_conflict hs hc hu hv hw huv he hx.first hz.first hx.aw hz.aw
    (separate hx.first hz.first) hxw hzw hxz
    (hs.save hc hx.adjacent (visible p hu.1 hx.second.1))
    (hs.save hc hz.adjacent (visible p hv.1 hz.second.1))

theorem StateCut.unique_point (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : pointed K O P W u w) (hv : pointed K O P W v w)
    (hw : 1 ≤ dg K w) : u=v ∨ (K).Adj u v := by
  by_cases hn : u=v
  · exact .inl hn
  right
  by_contra h
  obtain ⟨a,b,hf⟩ := hs.pair hc hu
  obtain ⟨c,d,hg⟩ := hs.pair hc hv
  have hh := (hs.wide hc hu hw).1.le
  have either {z} (hz : closedAt K O W v z) (hzw : (K).Adj z w) : False := by
    have avoid {x} (hx : closedAt K O W u x) : ¬(K).Adj x w := by
      intro h'
      have he := sole hh h'.symm hzw.symm
      subst x
      exact h (closed_same_edge hc hs hu.1 hv.1 hx hz hn)
    exact hs.no_two hc hv hu hw (Ne.symm hn) (fun he => h he.symm) hg hf
      (avoid hf.first) (avoid hf.second)
  exact hs.no_two hc hu hv hw hn h hf hg (either hg.first) (either hg.second)

#print axioms at_most_two
#print axioms StateCut.unique_point
end
end ClackyTLIR.Split
