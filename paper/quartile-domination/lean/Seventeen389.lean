import Window389
import LastFixed389
import Large389

/-! Written on the Wall II, 389a. The formerly outstanding degree-17
case, together with the existing result for degrees at least 18. -/
open Finset SimpleGraph
namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- No connectivity or quartile assumption is needed for the central bound. -/
theorem Grid.sixty (hn : 0 < Fintype.card V) (h : Fintype.card V ≤ 60*mult G)
    (hd : ∀ v, 3 ≤ G.degree v) : 100000 * gamma G < 1699782 * mult G := by
  have hz : low G = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    have h1 := (mem_filter.mp hv).2
    have h2 := hd v
    omega
  obtain ⟨p,hp,hs,hv⟩ := Grid.complete
  have h1 := Grid.reduce G hz h p (fun t ht => Grid.Price.applies G hz h ht (hv t ht))
  rw [hs,hp] at h1
  have hm : (0:ℝ) < mult G := by exact_mod_cast (show 0 < mult G by omega)
  have h2 := mul_lt_mul_of_pos_left Grid.arithmetic hm
  have h3 : 100000*(gamma G:ℝ) < 1699782*mult G := by linarith only [h1,h2]
  exact_mod_cast h3

theorem seventeen (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hq : quart G = 17) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  refine Nat.lt_of_not_ge fun hf => ?_
  have hz := ((Fixed.top G hc hn hf).1 hq).1
  have h := quart_range G hn
  rw [hq,hz] at h hf
  have := Grid.sixty G (by omega) (by omega) (high_only G (card_eq_zero.mp hz))
  omega

theorem large17 (hc : G.Connected) (hn : 2 < Fintype.card V) (hq : 17 ≤ quart G) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  rcases eq_or_lt_of_le hq with h | h
  · exact seventeen G hc hn h.symm
  · exact large G hc hn h

end WoW389
#print axioms WoW389.Grid.sixty
#print axioms WoW389.seventeen
#print axioms WoW389.large17
