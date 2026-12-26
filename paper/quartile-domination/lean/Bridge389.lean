import Small389
import Large389
import Few389
import Exact389

/- This module states an explicit remaining hypothesis. It does not claim
   to close either of the frozen tasks. -/
open Finset SimpleGraph
namespace WoW389

def Outstanding {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  4 ≤ quart G ∧ quart G ≤ 17 ∧
  2 * (mult G * (quart G + (low G).card)) ≤ Fintype.card V + (low G).card ∧
  Batch.sizeMin (quart G)*mult G + Batch.lowFactor (quart G)*(low G).card <
    100*Fintype.card V ∧
  (5 ≤ quart G → Batch.sharperSize (quart G)*mult G +
    Batch.sharperLow (quart G)*(low G).card < 100*Fintype.card V) ∧
  Batch.Limits (mult G) (low G).card ∧
  Batch.Last (quart G) (mult G) (low G).card ∧
  Fixed.Top (Fintype.card V) (quart G) (mult G) (low G).card ∧
  Fixed.FinalRange (Fintype.card V) (quart G) (mult G) (low G).card ∧
  (quart G = 4 → 3 ≤ mult G →
    low G = ∅ ∧ Fintype.card V = 8 * mult G ∧ gamma G = 4 * mult G ∧
    freq G 3 = mult G ∧ freq G 4 = mult G ∧
    (∀ B : Finset V, 11 * mult G + 26 * cut G B ≤ 13 * ∑ v, G.degree v) ∧
    (5 ≤ mult G → ∀ A : Finset V, Route.Nice G A → ¬ Route.Nice G Aᶜ))

theorem locate {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) : Outstanding G := by
  have hl : 4 ≤ quart G := by
    by_contra! h
    have := small G hc hn (by omega)
    unfold fails at hf
    omega
  have hu : quart G ≤ 17 := by
    by_contra! h
    have := large G hc hn (by omega)
    unfold fails at hf
    omega
  refine ⟨hl,hu,(Nat.mul_le_mul_left 2 hf).trans (twice_gamma G),
    Batch.necessary G hc hn hf hl hu,fun h => Batch.stronger G hc hn hf h hu,
    Batch.low_cap G hc hn hf hl hu,Batch.last G hc hn hf,Fixed.top G hc hn hf,
    Fixed.restricted G hc hn hf,?_⟩
  · intro hq hm
    obtain ⟨a,b,c,d,e⟩ := tight4 G hn hq hm hf
    refine ⟨a,b,c,d,e,near_obstruction G hn hq hm hf,?_⟩
    intro h5 A h1 h2
    have := Route.nice_cut hn hq h5 h1 h2
    unfold fails at hf
    omega

def Remaining : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card V → Outstanding G → ¬fails G

theorem upper_of_remaining (rest : Remaining) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V →
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let d := (Finset.univ.val.map (fun v : V => G.degree v)).sort (· ≤ ·)
      let m := Finset.univ.sup (fun v : V =>
        (Finset.univ.filter (fun w => G.degree w = G.degree v)).card)
      let a := (Finset.univ.filter (fun v : V => G.degree v ≤ 2)).card
      let i := (Fintype.card V + 3) / 4
      γ + 1 ≤ m * (d.getD (i-1) 0 + a) := by
  intro V _ _ G _ hc hn
  change gamma G + 1 ≤ mult G * (quart G + (low G).card)
  exact Nat.lt_of_not_ge (fun h => rest V G hc hn (locate G hc hn h) h)

theorem original_of_remaining (rest : Remaining) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 4 ∣ Fintype.card V →
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let d := (Finset.univ.val.map (fun v : V => G.degree v)).sort (· ≤ ·)
      let m := Finset.univ.sup (fun v : V =>
        (Finset.univ.filter (fun w => G.degree w = G.degree v)).card)
      let a := (Finset.univ.filter (fun v : V => G.degree v ≤ 2)).card
      let i := Fintype.card V / 4
      γ + 1 ≤ m * (d.getD (i-1) 0 + a) := by
  intro V _ _ G _ hc hn h4
  have h := upper_of_remaining rest V G hc hn
  have e : (Fintype.card V + 3) / 4 = Fintype.card V / 4 := by omega
  rw [e] at h
  exact h

end WoW389
#print axioms WoW389.locate
#print axioms WoW389.upper_of_remaining
#print axioms WoW389.original_of_remaining
