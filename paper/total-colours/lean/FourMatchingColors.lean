import CenterGraph
namespace ClackyTLIR
open SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V]

/-- Convert the red subgraph and the vertex bits to the literal
Fin 2 / Sym2 coloring required by the original problem. -/
theorem twoTotalToColors (G : SimpleGraph V) [DecidableRel G.Adj] (ht : TwoTotal G) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v := by
  classical
  obtain ⟨R,bit,hR,hbit,h1,h0⟩ := ht
  let a (v : V) : Fin 2 := if bit v = 1 then 1 else 0
  let b (e : Sym2 V) : Fin 2 := if e ∈ R.edgeSet then 1 else 0
  let d (i : Fin 2) (v : V) := (univ.filter (fun w => G.Adj v w ∧ b s(v,w) = i)).card +
    if a v = i then 1 else 0
  have hr (v : V) : d 1 v = dg R v + bit v := by
    have hc : univ.filter (fun w => G.Adj v w ∧ b s(v,w) = 1) = R.neighborFinset v := by
      ext w
      simp [b,mem_neighborFinset]
      exact fun h => hR h
    dsimp only [d]
    rw [hc,card_neighborFinset_eq_degree,←dg_eq]
    have hv := hbit v
    by_cases h : bit v = 1
    · simp [a,h]
    · have h' : bit v = 0 := by omega
      simp [a,h']
  have hb (v : V) : d 0 v = dg G v - dg R v + (1-bit v) := by
    have hc : univ.filter (fun w => G.Adj v w ∧ b s(v,w) = 0) = (G \ R).neighborFinset v := by
      ext w
      simp [b,mem_neighborFinset]
    dsimp only [d]
    rw [hc,card_neighborFinset_eq_degree,←dg_eq,dg_sdiff G R hR]
    have hv := hbit v
    by_cases h : bit v = 1
    · simp [a,h]
    · have h' : bit v = 0 := by omega
      simp [a,h']
  refine ⟨a,b,?_⟩
  intro _ u v h
  change d (b s(u,v)) u ≠ d (b s(u,v)) v
  by_cases he : R.Adj u v
  · rw [show b s(u,v) = 1 from by simp [b,he],hr,hr]
    exact h1 u v he
  · rw [show b s(u,v) = 0 from by simp [b,he],hb,hb]
    exact h0 u v h he

theorem parityFourMatchingColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (hind : FourMatching (paritySameGraph G)) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
  twoTotalToColors G (parityFourMatchingTwoTotal G hd hind)

#print axioms twoTotalToColors
#print axioms parityFourMatchingColors
end
end ClackyTLIR
