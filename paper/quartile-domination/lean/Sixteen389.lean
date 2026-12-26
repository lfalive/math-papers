import MeanPair389
import PricePair389
import Birk389
import Seventeen389
import Exact389

/-! Written on the Wall II, 389a. The entire degree-16 case. -/
open Finset SimpleGraph
namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Lottery in
/-- No connectivity or quartile assumption is needed for the central bound. -/
theorem Lottery.fiftySix (hn : Fintype.card V ≤ 56 * mult G)
    (hd : ∀ v, 3 ≤ G.degree v) : 1000000 * gamma G ≤ 15998486 * mult G := by
  have h : (P:ℝ) * gamma G ≤ 15998486 * mult G := by
    linarith only [pairs_bound G rounding hd,unforced_total G hn hd]
  rw [P] at h
  exact_mod_cast h

theorem sixteen (hc : G.Connected) (hn : 2 < Fintype.card V) (hq : quart G = 16) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  refine Nat.lt_of_not_ge fun hf => ?_
  have hz := ((Fixed.restricted G hc hn hf).2.1 hq).1
  have h := quart_range G hn
  rw [hq,hz] at h hf
  have := Lottery.fiftySix G (by omega) (high_only G (card_eq_zero.mp hz))
  omega

theorem large16 (hc : G.Connected) (hn : 2 < Fintype.card V) (hq : 16 ≤ quart G) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  rcases eq_or_lt_of_le hq with h | h
  · exact sixteen G hc hn h.symm
  · exact large17 G hc hn h

end WoW389
#print axioms WoW389.Lottery.fiftySix
#print axioms WoW389.sixteen
#print axioms WoW389.large16
