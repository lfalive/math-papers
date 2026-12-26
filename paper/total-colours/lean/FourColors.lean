import Restore
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


theorem reserve_full {G : SimpleGraph V} {p : V → ℕ} (hc : GoodCut G p)
    (ho : Optimal G p) : ∃ J, Reserve G p J := by
  let K := parityBad G p
  let O := parityOptionalHost G p
  let P := univ.filter fun u => p u=1 ∧ (options K O u).Nonempty ∧
    ∃ v, K.Adj u v ∧ (options K O v).Nonempty
  have hm (u : V) : u ∈ P ↔ p u=1 ∧ (options K O u).Nonempty ∧
      ∃ v, K.Adj u v ∧ (options K O v).Nonempty := by simp [P]
  have h (u v : V) (he : K.Adj u v) (hp : p u=1)
      (hu : (options K O u).Nonempty) (hv : (options K O v).Nonempty) :
      u ∈ P ∧ v ∈ P :=
    ⟨(hm _).mpr ⟨hp,hu,_,he,hv⟩,(hm _).mpr ⟨he.2.1.symm.trans hp,hv,_,he.symm,hu⟩⟩
  have hs : StateCut G p P ∅ := by
    refine ⟨?_,by simp,fun s _ _ _ => (ho s).1⟩
    intro u hu
    obtain ⟨hp,h1,v,he,h2⟩ := (hm _).mp hu
    refine ⟨hp,⟨v,(h _ _ he hp h1 h2).2,he⟩,?_⟩
    change (room K O ∅ u).Nonempty
    simpa [room,options] using h1
  obtain ⟨J,hj⟩ := solve_state hs hc ho
  refine ⟨J,?_,hj.one,hj.separate,?_⟩
  · intro u v huv
    obtain ⟨h1,h2,h3,_⟩ := hj.valid _ _ huv
    exact ⟨h1,h2,h3⟩
  intro u v he hp hu hv
  obtain ⟨h1,h2⟩ := h _ _ he hp (card_pos.mp hu) (card_pos.mp hv)
  exact hj.cover u v he h1 h2

theorem parityFourColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, dg (paritySameGraph G) v ≤ 4) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
by
  apply of_optimal_reserve G hd
  intro q hm hc
  exact reserve_full (fixed_cut G hd q hm hc) (optimal_nat G hm hc)

theorem degreeFourColors (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v ≤ 4) :
    ∃ (a : V → Fin 2) (b : Sym2 V → Fin 2),
      let d := fun i : Fin 2 => fun v : V =>
        (Finset.univ.filter (fun w => G.Adj v w ∧ b s(v,w)=i)).card + if a v=i then 1 else 0
      ∀ u v, G.Adj u v → d (b s(u,v)) u ≠ d (b s(u,v)) v :=
by
  apply parityFourColors G
  intro v
  apply (DengQiu.dg_mono (show paritySameGraph G ≤ G from fun _ _ he => he.1) v).trans
  rw [dg_eq]
  exact hd v

#print axioms reserve_full
#print axioms parityFourColors
#print axioms degreeFourColors
end
end ClackyTLIR.Split
