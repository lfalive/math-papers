import SqExp389

/-! Verification of density intercepts by a single logarithm per block. -/
open Finset Real
namespace WoW389.Pri.Arith
noncomputable section

def num (h j : ℕ) := (h+1)*S*(j+1)^(h*(j+1))
def den (h j q : ℕ) := q*160^h*j^(h*j)

theorem num_pos (h j : ℕ) : 0 < num h j := by unfold num S; positivity
theorem den_pos (h j : ℕ) {q : ℕ} (hQ : 0 < q) : 0 < den h j q := by
  cases j with
  | zero => simp [den]; positivity
  | succ j => unfold den; positivity

theorem stair_ratio (h j : ℕ) :
    log ((j:ℝ)^(h*j)) - h * (j:ℝ) * log 160 =
      h * (stair 160 j + j) := by
  by_cases hj : j = 0
  · simp [hj,stair]
  · unfold stair level
    rw [log_pow,log_div (by positivity) (by norm_num)]
    push_cast
    ring

theorem wage_log (h j : ℕ) {q : ℕ} (hq : 0 < q) :
    log ((num h j:ℝ)/den h j q) - h =
      log (((h:ℝ)+1)/((q:ℝ)/S)) + h * (stair 160 (j+1) - stair 160 j) := by
  have hp : (S:ℝ) ≠ 0 := Spos.ne'
  have hj : 0 < (j:ℝ)^(h*j) := by
    cases j with
    | zero => simp
    | succ j => positivity
  have hx : 0 < (q:ℝ) := by exact_mod_cast hq
  unfold num den
  push_cast
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) hp,log_mul (by positivity) hj.ne',
    log_mul hx.ne' (by positivity),log_pow 160 h,log_div (by positivity) (by positivity),
    log_div hx.ne' hp]
  have e := stair_ratio h (j+1)
  rw [Nat.cast_add,Nat.cast_one] at e
  linarith only [e,stair_ratio h j]

def wageTest (h j q z : ℕ) : Bool :=
  q == 0 || (decide (z ≤ R) && decide (R * den h j q ≤ sq 60 (R-z) * num h j))

theorem wage_unit {h j q z : ℕ} (hc : wageTest h j q z = true) :
    (↑(q*(U+z):ℕ):ℝ) ≤ S * U * unitBase ((q:ℝ)/S) h 160 j + ↑(q*(h*U):ℕ) := by
  by_cases hq : q = 0
  · simp [hq,unitBase]
  simp only [wageTest,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,hq,
    false_or] at hc
  have hz := log_down (num_pos _ _) (den_pos _ _ (Nat.pos_of_ne_zero hq)) hc.1 hc.2
  have he := wage_log h j (Nat.pos_of_ne_zero hq)
  unfold unitBase
  rw [add_assoc (1:ℝ),← he]
  push_cast
  have hp := Spos
  field_simp
  linarith only [hz]

def wageCheck (w : ℕ → ℕ) (h z b : ℕ) : Bool :=
  allBelow (fun j => wageTest h j (w j) (digit 16 z j)) 159 &&
    decide (160*U*b + acc (fun j => w j * (h*U)) 159 ≤
      acc (fun j => w j * (U + digit 16 z j)) 159)

theorem wage_checked {w : ℕ → ℕ} {h z b : ℕ} (hc : wageCheck w h z b = true) :
    (b:ℝ)/S ≤ (∑ j ∈ range 159, unitBase ((w j:ℝ)/S) h 160 j) / 160 := by
  simp only [wageCheck,Bool.and_eq_true,decide_eq_true_eq,acc_eq] at hc
  have ha := sum_le_sum (s := range 159)
    fun j hj => wage_unit (all_ok hc.1 j (mem_range.mp hj))
  rw [sum_add_distrib,← mul_sum] at ha
  have hh := Nat.cast_le (α := ℝ) |>.mpr hc.2
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_sum] at hh
  have hz := le_of_add_le_add_right (hh.trans ha)
  push_cast at hz
  rw [div_le_div_iff₀ Spos (by norm_num)]
  exact le_of_mul_le_mul_left (by linarith only [hz]) Upos

#print axioms wage_checked
end
end WoW389.Pri.Arith
