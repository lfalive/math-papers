import MatchingChoice
namespace ClackyTLIR
open SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V]

def paritySameGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj v w:=G.Adj v w ∧ dg G v%2=dg G w%2
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless:=⟨fun v h=>G.loopless.irrefl v h.1⟩

def parityOptionalHost (G : SimpleGraph V) (p : V→ℕ) : SimpleGraph V where
  Adj v w:=G.Adj v w ∧ p v≠p w ∧ dg G v%2=dg G w%2
  symm:=⟨fun _ _ h=>⟨h.1.symm,Ne.symm h.2.1,h.2.2.symm⟩⟩
  loopless:=⟨fun v h=>G.loopless.irrefl v h.1⟩

theorem dg_union_add {H J : SimpleGraph V} (hd : ∀ v w, H.Adj v w → ¬ J.Adj v w) (v : V) :
    dg (H ⊔ J) v = dg H v + dg J v := by
  classical
  rw [dg_eq,dg_eq H,dg_eq J,←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree,
    ←card_neighborFinset_eq_degree,neighborFinset_sup_of_disjoint v (SimpleGraph.disjoint_left.mpr hd),
    card_disjUnion]

theorem parity_partition (G : SimpleGraph V) (p : V → ℕ) (v : V) :
    dg (paritySameGraph G) v = dg (parityBad G p) v + dg (parityOptionalHost G p) v := by
  have he : paritySameGraph G = parityBad G p ⊔ parityOptionalHost G p := by
    ext x y
    change (_ ∧ _) ↔ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)
    by_cases h : p x=p y <;> simp [h]
  rw [he]
  exact dg_union_add (H:=parityBad G p) (J:=parityOptionalHost G p) (fun _ _ h h' => h'.2.1 h.2.1) v

def closePairs (G : SimpleGraph V) (p : V → ℕ) : SimpleGraph V where
  Adj v w := (parityBad G p).Adj v w ∧ dg G v ≤ dg G w+2 ∧ dg G w ≤ dg G v+2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1.1⟩

/-- Residual matching with at least three optional edges per close pair.
An optional edge can simultaneously touch two different residual pairs. -/
theorem parityMatchingSumTwoTotal [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℕ) (hp : ∀ v, p v ≤ 1)
    (hm : ∀ v, dg (parityBad G p) v ≤ 1)
    (hs : ∀ v w, (parityBad G p).Adj v w → dg G v ≤ dg G w+2 → dg G w ≤ dg G v+2 →
      5 ≤ dg (paritySameGraph G) v + dg (paritySameGraph G) w) : TwoTotal G := by
  classical
  let O := parityOptionalHost G p
  let B := parityBlueBase G p
  let K := closePairs G p
  have hle : K ≤ parityBad G p := fun _ _ h => h.1
  have hm' (v : V) : dg K v ≤ 1 := (DengQiu.dg_mono hle v).trans (hm v)
  have hd (v w : V) (h : K.Adj v w) (h' : O.Adj v w) : False := h'.2.1 h.1.2.1
  have hc (v w : V) (h : K.Adj v w) : 3 ≤ dg O v + dg O w := by
    have hh := hs v w h.1 h.2.1 h.2.2
    rw [parity_partition G p v,parity_partition G p w] at hh
    dsimp [O]
    have := hm v
    have := hm w
    omega
  let d (v : V) : ℤ := 2*(dg B v : ℤ) - dg G v
  obtain ⟨T,ht,hsep⟩ := Choice.matching_choice K O d hm' hd hc
  have he (v : V) : dg (B ⊔ T) v = dg B v + dg T v :=
    dg_union_add (H:=B) (J:=T) (fun _ _ h h' => (ht h').2.1 h.2) v
  apply parityRawMatchingTwoTotal G p hp hm T (fun _ _ h => ht h)
  intro v w hvw
  change RawPairSafe (dg G v) (dg G w) (dg (B ⊔ T) v) (dg (B ⊔ T) w)
  rw [he,he]
  unfold RawPairSafe
  by_cases h : K.Adj v w
  · have hn := hsep v w h
    dsimp [d] at hn
    omega
  · have hn : ¬ (dg G v ≤ dg G w+2 ∧ dg G w ≤ dg G v+2) := fun hi => h ⟨hvw,hi⟩
    omega

#print axioms parityMatchingSumTwoTotal
end
end ClackyTLIR
