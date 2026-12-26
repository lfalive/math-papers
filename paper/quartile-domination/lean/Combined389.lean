import Fourth389
import Reduced389

/-! A conditional reduction of both quartile conventions to the degrees from 5 to 15. -/
open Finset SimpleGraph
namespace WoW389

def Middle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop := 5 ≤ quart G ∧ Window15 G

theorem middle_of_fails {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) : Middle G := by
  have h := locate15 G hc hn hf
  refine ⟨?_,h⟩
  by_contra! he
  have he' : quart G = 4 := by have := h.1; omega
  exact (Nat.not_succ_le_self _) ((four G hc hn he').trans hf)

def MissingMiddle : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card V → Middle G → ¬fails G

theorem remaining_of_middle (rest : MissingMiddle) : Remaining15 :=
  fun V _ _ G _ hc hn _ h => rest V G hc hn (middle_of_fails G hc hn h) h

theorem upper_of_middle (rest : MissingMiddle) :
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
  exact upper_of_remaining15 (remaining_of_middle rest)

theorem original_of_middle (rest : MissingMiddle) :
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
  have h := upper_of_middle rest V G hc hn
  have e : (Fintype.card V + 3) / 4 = Fintype.card V / 4 := by omega
  rw [e] at h
  exact h

end WoW389
#print axioms WoW389.middle_of_fails
#print axioms WoW389.upper_of_middle
#print axioms WoW389.original_of_middle
