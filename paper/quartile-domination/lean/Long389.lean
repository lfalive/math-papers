import Valuation389

/-! Exponential envelope for all degrees at least sixteen. -/
open Finset
namespace WoW389.Anchor
noncomputable section
open Lottery

def factor (d : ℕ) : ℝ := 30000000000 + d*2000000000

theorem high_charge {d : ℕ} (hd : 16 ≤ d) (q k : ℕ) :
    (charge d q k:ℝ) ≤ 7920000000 + factor d*(1/4)^k := by
  have he : charge d q k = ownPay k + d*incoming k := by
    simp [charge,meter,show ¬ d ≤ 11 by omega,ownPay]
    omega
  have h := Nat.add_le_add (point k).1 (Nat.mul_le_mul_left d (point k).2)
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h1
  rw [he,Nat.cast_add,Nat.cast_mul,div_pow,one_pow]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^k)
  rw [mul_add,mul_add _ 7920000000,mul_left_comm _ (factor d),mul_one_div,
    div_self (by positivity),mul_one]
  unfold factor
  linarith only [h1]

theorem half_power (n : ℕ) (a : ℝ) (q : ℕ) :
    half n (fun j => a*(1/4)^(q+j)) = a*(1/4)^q*(5/8)^n := by
  induction n generalizing q with
  | zero => simp [half,bin_zero]
  | succ n ih =>
    rw [half,bin_succ]
    have he : shift (fun j => a*(1/4)^(q+j)) =
        fun j => a*(1/4)^(q+1+j) := by
      funext j
      rw [shift,show q+1+j=q+(j+1) by omega]
    unfold half at ih
    rw [he,ih,ih,pow_succ _ q,pow_succ _ n]
    ring

theorem factor_pos (d : ℕ) : 0 < factor d := by unfold factor; positivity

theorem tail_value {d : ℕ} (hd : 16 ≤ d) : factor d*(5/8)^(d-1) ≤ 80000000 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [factor]
  | succ d hd ih =>
    have he : factor (d+1)*(5/8) ≤ factor d := by
      unfold factor
      push_cast
      linarith only [Nat.cast_nonneg (α:=ℝ) d]
    refine le_trans ?_ ih
    have hx : d+1-1=d-1+1 := by omega
    rw [hx,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by positivity)

theorem charge_bound {d q : ℕ} (hd : 3 ≤ d) (hq : 2*q ≤ d-1) :
    half (loose d q) (fun k => (charge d q (q+k):ℝ)) ≤ 2*goalD d := by
  by_cases hl : d < 16
  · exact vertex_bound hd hl hq
  have hv := le_of_not_gt hl
  let n := loose d q
  have h : half n (fun k => (charge d q (q+k):ℝ)) ≤
      half n (fun k => 7920000000 + factor d*(1/4)^(q+k)) :=
    bin_mono ⟨by norm_num,by norm_num⟩ n (fun k => high_charge hv q (q+k))
  rw [← half_const,half_power] at h
  have hh : ((1:ℝ)/4)^q ≤ ((5:ℝ)/8)^(2*q) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (factor_pos d).le) (by positivity : (0:ℝ) ≤ (5/8)^n)
  rw [mul_assoc (factor d) (((5:ℝ)/8)^(2*q)) _,← pow_add,show 2*q+n = d-1 by unfold n loose; omega] at he
  rw [goalD,ite_eq_right (by omega : ¬d ≤ 11),Nat.cast_ofNat]
  change half n _ ≤ _
  linarith only [h,he,tail_value hv]

#print axioms charge_bound
end
end WoW389.Anchor
