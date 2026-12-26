import AnchorEdge3_389
import AnchorEdge4_389
import AnchorEdge5_389
import AnchorEdge6_389
import AnchorEdge7_389
import AnchorEdge8_389
import AnchorEdge9_389
import AnchorEdge10_389
import AnchorEdge11_389

/-! Check all small oriented edge types and all sign overlaps, using integer binomial sums. -/
open Finset
namespace WoW389.Anchor
noncomputable section
open Pri.Arith

variable {d q t e r u x y : ℕ}

theorem edge_cert (hd : 3 ≤ d) (hde : d ≤ e) (he : e ≤ 11) (ht : t ≤ 2) :
    testEdge d e t = true := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
    d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 := by omega
  · exact cost3 ⟨hde,he⟩ ht
  · exact cost4 ⟨hde,he⟩ ht
  · exact cost5 ⟨hde,he⟩ ht
  · exact cost6 ⟨hde,he⟩ ht
  · exact cost7 ⟨hde,he⟩ ht
  · exact cost8 ⟨hde,he⟩ ht
  · exact cost9 ⟨hde,he⟩ ht
  · exact cost10 ⟨hde,he⟩ ht
  · exact cost11 ⟨hde,he⟩ ht

theorem edge_ok (hd : 3 ≤ d) (hde : d ≤ e) (he : e ≤ 11)
    (hq : ok d q t) (hr : ok e r u) (ht : t=0 ↔ u=0)
    (hx : x+y ≤ rem d q t) (hy : x+y ≤ rem e r u) :
    joint d q t e r u x y ≤ mass d q t e r u x y * den t *
      (shift0 + allowance d q t + allowance e r u) := by
  have h := edge_cert hd hde he hq.2.1
  unfold ok at hq hr
  unfold testEdge at h
  have h1 := all_ok (all_ok (all_ok h q (by omega)) r (by omega)) u (by omega)
  unfold edgeTest at h1
  rw [ite_eq_left ⟨hq,hr,ht⟩] at h1
  exact of_decide_eq_true (all_ok (all_ok h1 x (by omega)) y (by omega))

theorem toss_bound (n : ℕ) (f : ℕ → ℕ) {c : ℝ} {g : ℕ → ℝ}
    (hf : ∀ k, c * g k ≤ (f k:ℝ)) :
    2^n*c*Lottery.bin (1/2) n g ≤ (toss n f:ℝ) := by
  rw [toss,acc_eq,Nat.cast_sum,Lottery.bin,mul_sum]
  apply sum_le_sum
  intro k hk
  have hy := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.cast_mul,Lottery.choose_ok,Lottery.pmf,
    show (1:ℝ)-1/2=1/2 by norm_num,mul_assoc _ (((1:ℝ)/2)^k) _,← pow_add,
    Nat.add_sub_of_le hy]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hf k)
    (Nat.cast_nonneg (α := ℝ) (n.choose k)))
  rw [div_pow,one_pow]
  field_simp

def averaged (t u a b : ℕ) := (both t u a b:ℝ)/den t
def half (n : ℕ) := Lottery.bin (1/2) n
def jointMean (d q t e r u x y : ℕ) :=
  let a := rem d q t - x-y
  let b := rem e r u - x-y
  half x fun i => half y fun j => half a fun k => half b fun h =>
    averaged t u (q+i+j+k) (r+i+(y-j)+h)

theorem den_pos (t : ℕ) : (0:ℝ)<den t := by unfold den; split <;> norm_num

theorem half_const (n : ℕ) (a : ℝ) (g : ℕ → ℝ) :
    a + half n g = half n (fun i => a + g i) := by
  induction n generalizing g with
  | zero => simp [half,Lottery.bin_zero]
  | succ n ih =>
    unfold half
    rw [Lottery.bin_succ,Lottery.bin_succ]
    have h := ih g
    have h' := ih (Lottery.shift g)
    unfold half Lottery.shift at *
    linarith only [h,h']

theorem cell_le (t u a b : ℕ) :
    den t * ((shift0:ℝ) + averaged t u a b) ≤ (cell t u a b:ℝ) := by
  rw [averaged,mul_add,mul_div_cancel₀ _ (den_pos _).ne',add_comm]
  have h := Int.self_le_toNat (both t u a b + den t * (shift0:ℤ))
  exact_mod_cast h

theorem joint_le :
    (mass d q t e r u x y:ℝ) * den t * ((shift0:ℝ)+jointMean d q t e r u x y) ≤
      joint d q t e r u x y := by
  unfold joint jointMean
  dsimp only
  rw [mass]
  push_cast
  conv_lhs => enter [1]; simp only [mul_assoc]
  rw [half_const]
  apply toss_bound
  intro i
  rw [half_const]
  apply toss_bound
  intro j
  rw [half_const]
  apply toss_bound
  intro k
  rw [half_const]
  exact toss_bound _ _ (fun h => cell_le _ _ _ _)

theorem joint_bound (hd : 3 ≤ d) (hde : d ≤ e) (he : e ≤ 11)
    (hq : ok d q t) (hr : ok e r u) (ht : t=0 ↔ u=0)
    (hx : x+y ≤ rem d q t) (hy : x+y ≤ rem e r u) :
    jointMean d q t e r u x y ≤ (allowance d q t:ℝ) + allowance e r u := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (edge_ok hd hde he hq hr ht hx hy)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,add_assoc] at h
  have hm : 0 < (mass d q t e r u x y:ℝ) := by unfold mass; positivity
  exact le_of_add_le_add_left ((mul_le_mul_iff_right₀ (mul_pos hm (den_pos t))).mp
    (joint_le.trans h))

#print axioms joint_bound
end
end WoW389.Anchor
