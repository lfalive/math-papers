import SqExp389

/-! Upper bounds for every strong/weak incidence fee in a row. -/
open Finset Real
namespace WoW389.Pri.Arith
noncomputable section

def whole (a : ℕ) := 160^(a+2)
def missed (a b j : ℕ) := j^a * ((1+b)*160^2 - b*j^2)
def test (a b j z : ℕ) : Bool :=
  decide (R * whole a ≤ sq 60 (R+z) * (whole a - missed a b j))

theorem whole_pos (a : ℕ) : 0 < whole a := by unfold whole; positivity

theorem gain_form {s l a b : ℕ} (hb : b = l-1) (ha : a = s+2*b) (x : ℝ) :
    gain s l x = 1 - x^a * (1+b-b*x^2) := by
  rw [ha,pow_add,pow_mul,hb]
  unfold gain two
  cases l with
  | zero => simp
  | succ l =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ (x^2) l]
    ring

theorem upper_log {s l a b j z : ℕ} (hb : b = l-1) (ha : a = s+2*b) (hj : j ≤ 159)
    (hc : test a b j z = true) : U * loss s l 160 j ≤ (z:ℝ) := by
  rw [test,decide_eq_true_eq] at hc
  have hn := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (Nat.mul_pos (show 0 < R by decide) (whole_pos a)) hc)
  have hmiss : b*j^2 ≤ (1+b)*160^2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have e : gain s l (level 160 j) = (↑(whole a - missed a b j:ℕ):ℝ) / whole a := by
    rw [gain_form hb ha,Nat.cast_sub (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hn))]
    unfold whole missed level
    rw [Nat.cast_mul,Nat.cast_sub hmiss]
    push_cast
    rw [pow_add (160:ℝ) a,div_pow]
    field_simp
    ring
  rw [loss,e,← log_inv,inv_div]
  exact log_up (whole_pos a) hn hc

def M := 320 * T * U
theorem Mpos : 0 < (M:ℝ) := by norm_num [M,T,U]

def sumFee (W : ℕ → ℕ) (c : ℕ) :=
  acc (fun j => W j * (digit 16 c j + digit 16 c (j+1))) 159 * (T+1)

theorem fee_checked {W : ℕ → ℕ} {s l a b c : ℕ} (hb : b = l-1) (ha : a = s+2*b)
    (hc : allBelow (fun j => test a b j (digit 16 c j)) 160 = true)
    (h : ℕ) (Q : ℕ → ℕ → ℝ) (hw : ∀ j, Q h j = (W j:ℝ)/S) :
    ((S:ℝ)*M) * charge 160 T Q h s l ≤ (sumFee W c:ℝ) := by
  have hu : ∀ j ≤ 159, U * loss s l 160 j ≤ (digit 16 c j:ℝ) :=
    fun j hj => upper_log hb ha hj (all_ok hc j (by omega))
  have hs := Spos
  have ht := Tpos
  have he : ((S:ℝ)*M) * charge 160 T Q h s l =
      ∑ j ∈ range 159, W j * (U * loss s l 160 j + U * loss s l 160 (j+1)) * (T+1:ℝ) := by
    unfold charge M
    rw [← mul_div_assoc,div_eq_mul_inv,mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [hw,toll]
    push_cast
    field_simp
    ring
  rw [he,sumFee,acc_eq,Nat.cast_mul,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro j hj
  have := mem_range.mp hj
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (hu _ (by omega)) (hu _ (by omega)))
      (Nat.cast_nonneg _)) (by positivity)

#print axioms fee_checked
end
end WoW389.Pri.Arith
