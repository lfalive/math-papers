import Budget16_389

/-! An integer repeated-squaring test for upper and lower logarithms.
The test uses only an under-estimate on the exponential side. -/
open Finset Real
namespace WoW389.Pri.Arith
noncomputable section

def U : ℕ := 10^14
def S : ℕ := 10^10
def T : ℕ := 10^18
def K : ℕ := 2^60
def R : ℕ := U*K

theorem Upos : 0 < (U:ℝ) := by norm_num [U]
theorem Spos : 0 < (S:ℝ) := by norm_num [S]
theorem Tpos : 0 < (T:ℝ) := by norm_num [T]
theorem Kpos : 0 < (K:ℝ) := by norm_num [K]
theorem Rpos : 0 < (R:ℝ) := by norm_num [R,U,K]

def sq : ℕ → ℕ → ℕ
| 0,a => a
| n+1,a => sq n (a^2/R)

theorem sq_le (n a : ℕ) : (sq n a:ℝ)/R ≤ ((a:ℝ)/R)^(2^n:ℕ) := by
  induction n generalizing a with
  | zero => simp [sq]
  | succ n ih =>
    rw [sq,pow_succ' (2:ℕ) n,pow_mul]
    refine (ih _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have h : (↑(a^2/R:ℕ):ℝ)*R ≤ (a:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self (a^2) R
    rw [div_pow,div_le_div_iff₀ Rpos (pow_pos Rpos 2),pow_two (R:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h Rpos.le

theorem sq_log {x : ℝ} (hx : 0 < x) (a : ℕ) (ha : R*x ≤ (sq 60 a:ℝ)) :
    U*log x ≤ a - (R:ℝ) := by
  have hb := (le_div_iff₀' Rpos).mpr ha
  have hc := hb.trans (sq_le 60 a)
  have hz : 0 < (a:ℝ)/R := lt_of_le_of_ne (by positivity)
    (fun e => by rw [← e,zero_pow (by decide : (2^60:ℕ) ≠ 0)] at hc; exact hx.not_ge hc)
  have he := log_le_log hx hc
  rw [Real.log_pow] at he
  change log x ≤ (K:ℝ)*log ((a:ℝ)/R) at he
  have hf := he.trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz) Kpos.le)
  have hg : (U:ℝ)*(K*((a:ℝ)/R-1)) = a - (R:ℝ) := by
    have h := Rpos
    rw [← mul_assoc,← Nat.cast_mul]
    change (R:ℝ)*_ = _
    field_simp
  exact (mul_le_mul_of_nonneg_left hf Upos.le).trans_eq hg

theorem log_up {n d z : ℕ} (hn : 0 < n) (hd : 0 < d)
    (h : R*n ≤ sq 60 (R+z)*d) :
    U*log ((n:ℝ)/d) ≤ (z:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : R*((n:ℝ)/d) ≤ (sq 60 (R+z):ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hd']
    exact_mod_cast h
  simpa using sq_log (by positivity) _ he

theorem log_down {n d z : ℕ} (hn : 0 < n) (hd : 0 < d) (hz : z ≤ R)
    (h : R*d ≤ sq 60 (R-z)*n) :
    (z:ℝ) ≤ U*log ((n:ℝ)/d) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : R*((d:ℝ)/n) ≤ (sq 60 (R-z):ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hn']
    exact_mod_cast h
  have hh := sq_log (by positivity) _ he
  rw [← inv_div,log_inv,Nat.cast_sub hz] at hh
  linarith

def allBelow (P : ℕ → Bool) : ℕ → Bool
| 0 => true
| n+1 => P n && allBelow P n

theorem all_ok {P : ℕ → Bool} {n : ℕ} (hc : allBelow P n = true) : ∀ j < n, P j = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at hc
    intro j hj
    by_cases h : j = n
    · exact h ▸ hc.1
    · exact ih hc.2 j (by omega)

def acc (P : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => P n + acc P n

theorem acc_eq (P : ℕ → ℕ) (n : ℕ) : acc P n = ∑ j ∈ range n, P j := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,sum_range_succ,ih,add_comm]

def digit (k a j : ℕ) := (a / 10^(k*j)) % 10^k

#print axioms log_up
#print axioms log_down
end
end WoW389.Pri.Arith
