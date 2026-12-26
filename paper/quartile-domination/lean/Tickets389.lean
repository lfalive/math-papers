import Mathlib.Data.Nat.Basic

/-! Finite arithmetic for the exceptional-neighbour rule.
All variables here are natural numbers. One unit is 10⁻¹², except for
the integer exponent, which occurs with denominator 128. -/

namespace WoW389.Grid

def scale : ℕ := 1000000000000

def den (d : ℕ) := 700^d
def num (t d i : ℕ) := den d - (t + (d-i)*(700-t)) * t^(d-1)

structure Ticket where
  bonus : ℕ
  exponent : ℕ
  ratio : ℕ
  gain : ℕ

def slot (t : ℕ) (W : List Ticket) (d : ℕ) : Ticket :=
  (W[d-3]?).getD ⟨0,128,scale,num t d 1 * scale / den d⟩

def Permitted (t d A : ℕ) (w : Ticket) : Prop :=
  0 < num t d 0 ∧
  69*w.bonus + 2*min 23 d*scale ≤ 69*scale ∧
  w.bonus * (den (d-1)-574^(d-1)) ≤ scale * num t (d-1) 0 ∧
  0 < w.exponent ∧ w.exponent ≤ 128 ∧ 0 < w.ratio ∧ 0 < w.gain ∧
  w.ratio * num t d 1 ≤ scale * num t d 1 + t * w.bonus * 574^(d-1) ∧
  w.gain^128 * (den d)^w.exponent ≤ num t d 1 ^ w.exponent * scale^128 ∧
  w.exponent^w.exponent * 271829^(128-w.exponent) * scale^128 ≤
    w.ratio^w.exponent * A^(128-w.exponent) * 128^w.exponent * 100000^(128-w.exponent)

instance (t d A : ℕ) (w : Ticket) : Decidable (Permitted t d A w) := by
  unfold Permitted; infer_instance

def charge (t d b : ℕ) (w : Ticket) :=
  min b (scale * num t d 0 * w.gain ^ d / (den d * scale ^ d))

def scan (t A b : ℕ) (W : List Ticket) : ℕ → ℕ
  | 0 => 1
  | k+1 => if Permitted t (k+3) A (slot t W (k+3)) then
      scan t A b W k * charge t (k+3) b (slot t W (k+3))
    else 0

def Verify (t A b : ℕ) (W : List Ticket) : Prop :=
  0 < A ∧ 0 < b ∧ b ≤ scale ∧
  b * den 63 * den 63 ^ 63 ≤ scale * num t 63 0 * num t 63 1 ^ 63 ∧
  A^60 ≤ scan t A b W 60

instance (t A b : ℕ) (W : List Ticket) : Decidable (Verify t A b W) := by
  unfold Verify; infer_instance

end WoW389.Grid
