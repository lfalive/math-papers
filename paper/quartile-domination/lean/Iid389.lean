import Degrees389

/-! Necessary order and multiplicity conditions for the original problem. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def Good (z J q s : ℕ) : Prop :=
  z ≤ P ∧ 100*J ≤ s ∧ 100*table z J + (s-100*J)*up z (J+3) P < 100*P*q

instance (z J q s : ℕ) : Decidable (Good z J q s) := by unfold Good; infer_instance

theorem necessary {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    {z J q s : ℕ} (hq : quart G = q) (h : Good z J q s) :
    s * mult G + 100 * (low G).card < 100 * Fintype.card V := by
  obtain ⟨hz,hJ,hu⟩ := h
  have hp := prob_ok hz
  have hm := mult_ge G hc hn
  have h2 : (1:ℝ) ≤ mult G := by exact_mod_cast (show 1 ≤ mult G by omega)
  have h3 := zero_lt_one.trans_le h2
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (low G).card)
  have ha : (mult G:ℝ) * (q + (↑(low G).card:ℝ)) ≤ (gamma G:ℝ) := by
    unfold fails at hf
    rw [hq] at hf
    exact_mod_cast hf
  have hb := (mul_le_mul_of_nonneg_left (ha.trans (iid G hp)) Ppos.le).trans (degree_value G hz J)
  have hu' := Nat.cast_lt (α := ℝ) |>.mpr hu
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hJ] at hu'
  push_cast at hu'
  have hj : 100*(J:ℝ) ≤ s := by exact_mod_cast hJ
  have hv : 0 ≤ P * value (prob z) (J+3) := by
    have he := raw_ok hz (J+3)
    have hn' : 0 ≤ deno (J+3) * value (prob z) (J+3) := he ▸ Nat.cast_nonneg _
    exact mul_nonneg Ppos.le (nonneg_of_mul_nonneg_right hn' (deno_pos _))
  by_contra! e
  have e' := Nat.cast_le (α := ℝ) |>.mpr e
  push_cast at e'
  have h5 := mul_le_mul_of_nonneg_right e' hv
  have h6 := mul_le_mul_of_nonneg_left (up_ok hz (J+3) P)
    (mul_nonneg (sub_nonneg.mpr hj) h3.le)
  linarith only [hb,h5,h6,mul_lt_mul_of_pos_right hu' h3,
    mul_le_mul_of_nonneg_left h4 Ppos.le]

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

theorem good9 : Good 420000 22 9 2251 := by decide +kernel
theorem good10 : Good 395000 26 10 2635 := by decide +kernel
theorem good11 : Good 370000 30 11 3044 := by decide +kernel
theorem good12 : Good 350000 34 12 3481 := by decide +kernel
theorem good13 : Good 330000 39 13 3944 := by decide +kernel
theorem good14 : Good 315000 44 14 4433 := by decide +kernel
theorem good15 : Good 300000 49 15 4950 := by decide +kernel
theorem good16 : Good 285000 54 16 5493 := by decide +kernel

def threshold : ℕ → ℕ
  | 9 => 2251
  | 10 => 2635
  | 11 => 3044
  | 12 => 3481
  | 13 => 3944
  | 14 => 4433
  | 15 => 4950
  | 16 => 5493
  | _ => 0

theorem tree_range {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    (h1 : 9 ≤ quart G) (h2 : quart G ≤ 16) :
    threshold (quart G) * mult G + 100 * (low G).card < 100 * Fintype.card V := by
  by_cases he : quart G = 9
  · rw [he]
    exact necessary G hc hn hf he good9
  by_cases he : quart G = 10
  · rw [he]
    exact necessary G hc hn hf he good10
  by_cases he : quart G = 11
  · rw [he]
    exact necessary G hc hn hf he good11
  by_cases he : quart G = 12
  · rw [he]
    exact necessary G hc hn hf he good12
  by_cases he : quart G = 13
  · rw [he]
    exact necessary G hc hn hf he good13
  by_cases he : quart G = 14
  · rw [he]
    exact necessary G hc hn hf he good14
  by_cases he : quart G = 15
  · rw [he]
    exact necessary G hc hn hf he good15
  by_cases he : quart G = 16
  · rw [he]
    exact necessary G hc hn hf he good16
  omega

#print axioms tree_range
end
end WoW389.Lottery
