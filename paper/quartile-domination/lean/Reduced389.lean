import Sixteen389
import Iid389
import Bridge389

/-! A conditional reduction of both frozen statements. There are twelve quartile
degrees left; none of the following theorems assumes the original conjecture. -/
open Finset SimpleGraph
namespace WoW389

def Window15 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  4 ≤ quart G ∧ quart G ≤ 15 ∧ Outstanding G ∧
    (9 ≤ quart G → Lottery.threshold (quart G) * mult G + 100 * (low G).card <
      100 * Fintype.card V)

theorem locate15 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) : Window15 G := by
  have he := locate G hc hn hf
  have hu : quart G ≤ 15 := by
    by_contra! h
    have := large16 G hc hn (by omega)
    unfold fails at hf
    omega
  exact ⟨he.1,hu,he,fun h => Lottery.tree_range G hc hn hf h (by omega)⟩

def Remaining15 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card V → Window15 G → ¬fails G

theorem upper_of_remaining15 (rest : Remaining15) :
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
  exact Nat.lt_of_not_ge (fun h => rest V G hc hn (locate15 G hc hn h) h)

theorem original_of_remaining15 (rest : Remaining15) :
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
  have h := upper_of_remaining15 rest V G hc hn
  have e : (Fintype.card V + 3) / 4 = Fintype.card V / 4 := by omega
  rw [e] at h
  exact h

end WoW389
#print axioms WoW389.locate15
#print axioms WoW389.upper_of_remaining15
#print axioms WoW389.original_of_remaining15
