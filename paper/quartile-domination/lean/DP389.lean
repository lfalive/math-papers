import Star389

/-! A finite upper-bound recurrence for arbitrary auxiliary graphs of maximum degree two.
Occupancy digits record the remaining degree and the number of attenuations. -/
open Finset
namespace WoW389.Lottery.DP
noncomputable section
open Pri.Arith

def basePay (a : ℕ) (k : ℕ) : ℤ :=
  if a=0 then (B 0 k:ℤ) else (B 1 k:ℤ) - B 0 k

def F (a : ℕ) : ℕ → ℕ → ℤ
| 0,k => basePay a k
| n+1,k => F a n (k+1) - F a n k

def pay (a n k : ℕ) : ℝ := (F a n k:ℝ) / S

theorem pay_step (a n k : ℕ) : pay a (n+1) k = pay a n (k+1) - pay a n k := by
  simp only [pay,F,Int.cast_sub,sub_div]

theorem pay_zero : pay 0 0 = due 0 := by
  funext k
  simp [pay,F,basePay,due]

theorem pay_one : pay 1 0 = fun k => -diff k := by
  funext k
  simp [pay,F,basePay,diff,due,sub_div]

def L : ℕ := 10^15
def Z : ℕ := 10^19
def den : ℕ := 1000000*277729
def mult (b : ℕ) := if b=0 then 277729^2 else if b=1 then 54000*277729 else 54000^2

def digit (x i : ℕ) := (x/16^i)%16
def first (x : ℕ) :=
  if digit x 0 ≠ 0 then 0 else if digit x 1 ≠ 0 then 1 else if digit x 2 ≠ 0 then 2
  else if digit x 3 ≠ 0 then 3 else if digit x 4 ≠ 0 then 4 else 5

def damp (t : ℕ) := if t=0 then 1 else if t≤2 then 0 else 5-t
def token (t : ℕ) : ℕ := 16^t

abbrev Rates := ℕ → ℕ → ℕ → ℕ
def shift (x : ℕ) : ℝ := ((x:ℝ)-Z)/L

def next (w : Rates) (a n z b C D : ℕ) : Bool :=
  let c := w a n C
  let d := w a (n+1) D
  decide (0 < c ∧ 0 < d ∧ den*c + mult b*d ≤ den*z + mult b*Z)

def bare (t : ℕ) := if t=0 then 4 else if t=1 then 5 else 1
def tilted (t : ℕ) := if t=0 then 3 else if t=1 then 4 else 0

def leaf (w : Rates) (a n z b c t : ℕ) : Bool :=
  digit c t == 0 || next w a n z b (c-token t+token (bare t)) (c-token t+token (tilted t))

def check (w : Rates) (a n c z : ℕ) : Bool :=
  if c = 0 then decide ((L:ℤ)*F a n 0 + (Z:ℤ)*S ≤ (z:ℤ)*S)
  else
    let t := first c
    let b := damp t
    let u := c-token t
    if t ≤ 1 then allBelow (leaf w a n z b u) 3
    else if t = 2 then
      decide (digit c 2 < 3) || next w a n z b
        (c-3*token 2 + 2*token 1) (c-3*token 2 + 2*token 0)
    else next w a n z b u u

def valid (w : Rates) :=
  ∀ a n c, 0 < w a n c → check w a n c (w a n c) = true

theorem multiplier {b : ℕ} (hb : b ≤ 2) :
    (mult b:ℝ) = den * (p*rho^b) := by
  obtain rfl|rfl|rfl : b=0 ∨ b=1 ∨ b=2 := by omega
  all_goals norm_num [mult,den,p,rho,Q]

theorem next_ok {w : Rates} {a n z b C D : ℕ} (hb : b ≤ 2)
    (h : next w a n z b C D = true) :
    0 < w a n C ∧ 0 < w a (n+1) D ∧
      shift (w a n C) + p*rho^b*shift (w a (n+1) D) ≤ shift z := by
  simp only [next,decide_eq_true_eq] at h
  refine ⟨h.1,h.2.1,?_⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr h.2.2
  push_cast at hh
  rw [multiplier hb] at hh
  have hd : 0 < (den:ℝ) := by norm_num [den]
  have hl : 0 < (L:ℝ) := by norm_num [L]
  unfold shift
  field_simp
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh]

theorem base_ok {w : Rates} {a n z : ℕ} (h : check w a n 0 z = true) :
    pay a n 0 ≤ shift z := by
  simp only [check,↓reduceIte,decide_eq_true_eq] at h
  have he := Int.cast_le (R := ℝ) |>.mpr h
  push_cast at he
  have hl : 0 < (L:ℝ) := by norm_num [L]
  rw [pay,shift,div_le_div_iff₀ Spos hl]
  linarith only [he]

inductive Book where
| nil
| node (a n c z : ℕ) (left right : Book)

def key (a n c : ℕ) := (16*a+n)*16^6+c

def lookup : Book → Rates
| .nil,_,_,_ => 0
| .node a n c z left right,x,y,u =>
  if x=a ∧ y=n ∧ u=c then z else
  if key x y u < key a n c then lookup left x y u else lookup right x y u

def certify (w : Rates) : Book → Bool
| .nil => true
| .node a n c z left right => check w a n c z && certify w left && certify w right

theorem check_found {w : Rates} {b : Book} (h : certify w b = true) (a n c : ℕ)
    (hz : 0 < lookup b a n c) : check w a n c (lookup b a n c) = true := by
  induction b with
  | nil => simp [lookup] at hz
  | node x y u z left right il ir =>
    rw [certify,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [lookup] at hz ⊢
    split at hz
    next he => rw [ite_eq_left he,he.1,he.2.1,he.2.2]; exact h.1.1
    next he =>
      rw [ite_eq_right he]
      split at hz
      next ht => rw [ite_eq_left ht]; exact il h.1.2 hz
      next ht => rw [ite_eq_right ht]; exact ir h.2 hz

#print axioms check_found
end
end WoW389.Lottery.DP
