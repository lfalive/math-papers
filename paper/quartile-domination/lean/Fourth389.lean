import Approach389
import Anchor389

/-! The full quartile-four case, with no restrictions on multiplicity or low vertices. -/
open Finset SimpleGraph
namespace WoW389

theorem four {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hq : quart G = 4) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  by_cases hm : 3 ≤ mult G
  · exact four_many G hn hq hm
  by_cases hz : low G = ∅
  · exact four_all_high G hn hq hz
  have ht := mult_ge G hc hn
  have he : mult G = 2 := by omega
  have ha : 1 ≤ (low G).card := Nat.pos_of_ne_zero (fun h => hz (card_eq_zero.mp h))
  have hg := Probe.two_low hc hn he hq ha
  rw [he,hq]
  omega

#print axioms four
end WoW389
