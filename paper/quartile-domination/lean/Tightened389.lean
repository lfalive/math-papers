import Narrow389
import Through389
import Combined389

/-! Both quartile conventions reduced to a narrower parameter range. -/
open Finset SimpleGraph
namespace WoW389

def Narrow {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  Middle G ∧ Lottery.lowLimits (quart G) (mult G) (low G).card ∧
  (Lottery.cutoff (quart G)*mult G + 1000*(low G).card +
    Lottery.lowCost (quart G)*((mult G-1)*(low G).card) < 1000*Fintype.card V) ∧
  (quart G = 14 →
    44677 * mult G + 1000 * (low G).card < 1000 * Fintype.card V ∧
    (low G).card ≤ 2 ∧ (3 ≤ mult G → (low G).card ≤ 1) ∧
    (4 ≤ mult G → (low G).card = 0) ∧
    (mult G = 2 → (low G).card = 2 → Fintype.card V = 104) ∧
    (mult G = 3 → (low G).card = 1 → Fintype.card V = 148)) ∧
  (quart G = 15 →
    (low G).card = 0 ∧ 50338 * mult G < 1000 * Fintype.card V ∧
    Fintype.card V ≤ 52 * mult G ∧ (mult G = 2 → 103 ≤ Fintype.card V) ∧
    (mult G = 3 → 152 ≤ Fintype.card V) ∧
    176297*(52*mult G-Fintype.card V) + missing15 G ≤ 292970*mult G ∧
    796*mult G < 1000*freq G 3 ∧
    ∀ d, 3 ≤ d ∧ d ≤ 15 →
      mult G ≤ 2 ∨ (mult G ≤ 3 ∧ d ≤ 14) ∨ (mult G ≤ 4 ∧ d ≤ 7) → freq G d = mult G)

theorem narrow_of_fails {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) : Narrow G :=
  ⟨middle_of_fails G hc hn hf,Lottery.low_range G hn hf,
    Lottery.order_range G hc hn hf (middle_of_fails G hc hn hf).1 (locate15 G hc hn hf).2.1,
    fourteen_range G hc hn hf,
    fun hq => by
      obtain ⟨ha,h1,h2,h3,h4⟩ := fifteen_range G hc hn hf hq
      obtain ⟨h5,h6⟩ := fifteen_gap G hc hn hf hq
      exact ⟨ha,h1,h2,h3,h4,h5,h6,filled15 G hc hn hf hq⟩⟩

def NarrowRemaining : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card V → Narrow G → ¬fails G

theorem middle_of_narrow (rest : NarrowRemaining) : MissingMiddle :=
  fun V _ _ G _ hc hn _ h => rest V G hc hn (narrow_of_fails G hc hn h) h

theorem upper_of_narrow (rest : NarrowRemaining) :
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
  exact upper_of_middle (middle_of_narrow rest)

theorem original_of_narrow (rest : NarrowRemaining) :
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
  have h := upper_of_narrow rest V G hc hn
  have e : (Fintype.card V + 3) / 4 = Fintype.card V / 4 := by omega
  rw [e] at h
  exact h

end WoW389
#print axioms WoW389.narrow_of_fails
#print axioms WoW389.upper_of_narrow
#print axioms WoW389.original_of_narrow
