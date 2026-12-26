import Pad389
open Finset SimpleGraph
namespace WoW389.Fixed
set_option maxHeartbeats 1500000

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exclude (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    {q m a : ℕ} (hq : quart G = q) (hm : mult G = m) (ha : (low G).card = a)
    (N k : ℕ) (hk : k+5 ≤ Fintype.card V)
    (h : bill N k m a < N.choose (k+1) * (m * (q+a))) : N < Fintype.card V := by
  by_contra! hN
  have z := padded G hc hn hf hk hN
  rw [hq,hm,ha] at z
  exact h.not_ge z

def Top (n q m a : ℕ) : Prop :=
  (q = 17 → a = 0 ∧ (m = 2 → n = 120)) ∧
  (q = 16 → (a = 0 ∨ (m = 2 ∧ a = 1 ∧ 115 ≤ n)) ∧
    (m = 2 → 109 ≤ n) ∧ (m = 3 → 161 ≤ n)) ∧
  (q = 15 → m = 2 → a ≤ 2 ∧ (a = 0 → 99 ≤ n) ∧
    (a = 1 → 105 ≤ n) ∧ (a = 2 → 111 ≤ n)) ∧
  (q = 14 → m = 2 → a ≤ 3 ∧ (a = 0 → 89 ≤ n) ∧
    (a = 1 → 94 ≤ n) ∧ (a = 2 → 100 ≤ n) ∧ (a = 3 → 107 ≤ n))

theorem top (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G) :
    Top (Fintype.card V) (quart G) (mult G) (low G).card := by
  have hm := mult_ge G hc hn
  have last := Batch.last G hc hn hf
  have hu := quart_range G hn
  have hl := (Nat.mul_le_mul_left 2 hf).trans (twice_gamma G)
  refine ⟨?_,?_,?_,?_⟩
  · intro hq
    rw [hq] at hu hl
    obtain ⟨ha1,ha2⟩ := last.1 hq
    have hmin : 26 ≤ Fintype.card V := by
      have := Nat.mul_le_mul_right (17 + (low G).card) hm
      omega
    have ex20 (hm' : mult G = 2) (ha' : (low G).card = 0) : 119 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 119 19
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex21 (hm' : mult G = 2) (ha' : (low G).card = 1) : 124 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 124 20
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    omega
  · intro hq
    rw [hq] at hu hl
    obtain ⟨ha1,ha2,ha3⟩ := last.2.1 hq
    have hmin : 26 ≤ Fintype.card V := by
      have := Nat.mul_le_mul_right (16 + (low G).card) hm
      omega
    have ex20 (hm' : mult G = 2) (ha' : (low G).card = 0) : 108 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 108 18
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex21 (hm' : mult G = 2) (ha' : (low G).card = 1) : 114 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 114 19
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex22 (hm' : mult G = 2) (ha' : (low G).card = 2) : 120 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 120 20
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex31 (hm' : mult G = 3) (ha' : (low G).card = 1) : 172 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 172 29
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex30 (hm' : mult G = 3) (ha' : (low G).card = 0) : 160 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 160 28
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    omega
  · intro hq
    rw [hq] at hu hl
    have ha1 := (Batch.low_cap G hc hn hf (by omega) (by omega)).1
    have hmin : 26 ≤ Fintype.card V := by
      have := Nat.mul_le_mul_right (15 + (low G).card) hm
      omega
    have ex20 (hm' : mult G = 2) (ha' : (low G).card = 0) : 98 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 98 17
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex21 (hm' : mult G = 2) (ha' : (low G).card = 1) : 104 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 104 18
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex22 (hm' : mult G = 2) (ha' : (low G).card = 2) : 110 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 110 19
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex23 (hm' : mult G = 2) (ha' : (low G).card = 3) : 116 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 116 19
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex24 (hm' : mult G = 2) (ha' : (low G).card = 4) : 120 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 120 20
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    omega
  · intro hq
    rw [hq] at hu hl
    have ha1 := (Batch.low_cap G hc hn hf (by omega) (by omega)).1
    have hmin : 26 ≤ Fintype.card V := by
      have := Nat.mul_le_mul_right (14 + (low G).card) hm
      omega
    have ex20 (hm' : mult G = 2) (ha' : (low G).card = 0) : 88 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 88 16
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex21 (hm' : mult G = 2) (ha' : (low G).card = 1) : 93 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 93 17
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex22 (hm' : mult G = 2) (ha' : (low G).card = 2) : 99 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 99 18
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex23 (hm' : mult G = 2) (ha' : (low G).card = 3) : 106 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 106 18
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    have ex24 (hm' : mult G = 2) (ha' : (low G).card = 4) : 112 < Fintype.card V := by
      apply exclude G hc hn hf hq hm' ha' 112 19
      · rw [hm',ha'] at hl
        omega
      · norm_num [bill,rest,Nat.choose_eq_descFactorial_div_factorial,Nat.factorial,Nat.descFactorial]
    omega
end WoW389.Fixed
#print axioms WoW389.Fixed.top
