import Clip389
open Finset SimpleGraph
namespace WoW389.Fixed
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
private theorem z120 : clipped 120 16 20 2 0 <
    Nat.choose 120 (16+1) * (3*20*(2*(17+0))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private theorem z115 : clipped 115 16 22 2 1 <
    Nat.choose 115 (16+1) * (3*22*(2*(16+1))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private theorem z116 : clipped 116 16 22 2 1 <
    Nat.choose 116 (16+1) * (3*22*(2*(16+1))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private theorem z109 : clipped 109 15 20 2 0 <
    Nat.choose 109 (15+1) * (3*20*(2*(16+0))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private theorem z161 : clipped 161 24 20 3 0 <
    Nat.choose 161 (24+1) * (3*20*(3*(16+0))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private theorem z162 : clipped 162 24 20 3 0 <
    Nat.choose 162 (24+1) * (3*20*(3*(16+0))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private theorem z99 : clipped 99 14 18 2 0 <
    Nat.choose 99 (14+1) * (3*18*(2*(15+0))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private theorem z105 : clipped 105 15 20 2 1 <
    Nat.choose 105 (15+1) * (3*20*(2*(15+1))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private theorem z111 : clipped 111 16 22 2 2 <
    Nat.choose 111 (16+1) * (3*22*(2*(15+2))) := by
  unfold clipped
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,fee,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

def FinalRange (n q m a : ℕ) : Prop :=
  (q = 17 → a = 0 ∧ 3 ≤ m) ∧
  (q = 16 → a = 0 ∧ (m = 2 → 110 ≤ n) ∧ (m = 3 → 163 ≤ n)) ∧
  (q = 15 → m = 2 → a ≤ 2 ∧ (a = 0 → 100 ≤ n) ∧
    (a = 1 → 106 ≤ n) ∧ (a = 2 → 112 ≤ n))

theorem restricted {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) : FinalRange (Fintype.card V) (quart G) (mult G) (low G).card := by
  have hm := mult_ge G hc hn
  obtain ⟨h₁,h₂,h₃,_⟩ := top G hc hn hf
  have hu := quart_range G hn
  refine ⟨?_,?_,?_⟩
  · intro hq
    rw [hq] at hu
    have hz := h₁ hq
    have e120 (hm' : mult G = 2) (ha' : (low G).card = 0) :=
      clip G hf hq hm' ha' 120 16 20 (by decide) (by decide) z120
    omega
  · intro hq
    rw [hq] at hu
    have hz := h₂ hq
    have e115 (hm' : mult G = 2) (ha' : (low G).card = 1) :=
      clip G hf hq hm' ha' 115 16 22 (by decide) (by decide) z115
    have e116 (hm' : mult G = 2) (ha' : (low G).card = 1) :=
      clip G hf hq hm' ha' 116 16 22 (by decide) (by decide) z116
    have e109 (hm' : mult G = 2) (ha' : (low G).card = 0) :=
      clip G hf hq hm' ha' 109 15 20 (by decide) (by decide) z109
    have e161 (hm' : mult G = 3) (ha' : (low G).card = 0) :=
      clip G hf hq hm' ha' 161 24 20 (by decide) (by decide) z161
    have e162 (hm' : mult G = 3) (ha' : (low G).card = 0) :=
      clip G hf hq hm' ha' 162 24 20 (by decide) (by decide) z162
    omega
  · intro hq
    rw [hq] at hu
    have hz := h₃ hq
    have e99 (hm' : mult G = 2) (ha' : (low G).card = 0) :=
      clip G hf hq hm' ha' 99 14 18 (by decide) (by decide) z99
    have e105 (hm' : mult G = 2) (ha' : (low G).card = 1) :=
      clip G hf hq hm' ha' 105 15 20 (by decide) (by decide) z105
    have e111 (hm' : mult G = 2) (ha' : (low G).card = 2) :=
      clip G hf hq hm' ha' 111 16 22 (by decide) (by decide) z111
    omega

theorem seventeen_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hq : quart G = 17) (hm : mult G = 2) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  refine Nat.lt_of_not_ge fun hf => ?_
  have h := ((restricted G hc hn hf).1 hq).2
  omega
end WoW389.Fixed
#print axioms WoW389.Fixed.restricted
#print axioms WoW389.Fixed.seventeen_two
