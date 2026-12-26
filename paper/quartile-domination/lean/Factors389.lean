import Budget389
import Nat389

open Finset
namespace WoW389
noncomputable section

theorem rate_mem {t : ℕ} (ht : t ≤ 50) : 0 ≤ rate t ∧ rate t ≤ 1 := by
  unfold rate
  constructor
  · positivity
  · have : (t:ℝ) ≤ 50 := by exact_mod_cast ht
    linarith

theorem ltTwo_step (t n : ℕ) :
    ltTwo t (n+1) = rate t * ltTwo t n + (1-rate t)*rate t^n := by
  unfold ltTwo
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring

theorem two_mem {t : ℕ} (ht : t ≤ 50) (d : ℕ) : 0 ≤ ltTwo t d ∧ ltTwo t d ≤ 1 := by
  obtain ⟨hr,hr'⟩ := rate_mem ht
  have hs : 0 ≤ 1-rate t := by linarith
  induction d with
  | zero => simp [ltTwo]
  | succ d ih =>
    rw [ltTwo_step]
    constructor
    · exact add_nonneg (mul_nonneg hr ih.1) (mul_nonneg hs (pow_nonneg hr _))
    · have := mul_le_mul_of_nonneg_left ih.2 hr
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr' (n := d)) hs
      linarith

theorem self_mem {t : ℕ} (ht : t ≤ 50) (d : ℕ) :
    0 ≤ selfProb t d ∧ selfProb t d ≤ 1 := by
  unfold selfProb
  have := two_mem ht d
  split <;> constructor <;> linarith

theorem near_mem {t : ℕ} (ht : t ≤ 50) (d : ℕ) :
    0 ≤ nearProb t d ∧ nearProb t d ≤ 1 := by
  unfold nearProb
  have h := two_mem ht (d-1)
  have h' := rate_mem ht
  have := mul_nonneg h'.1 h.1
  have := (mul_le_mul h'.2 h.2 h.1 zero_le_one).trans_eq (one_mul _)
  split <;> constructor <;> linarith

def factor (t d : ℕ) : ℝ := selfProb t d * nearProb t d ^ d

theorem factor_mem {t : ℕ} (ht : t ≤ 50) (d : ℕ) :
    0 ≤ factor t d ∧ factor t d ≤ 1 := by
  obtain ⟨ha,hb⟩ := self_mem ht d
  obtain ⟨hc,hd⟩ := near_mem ht d
  exact ⟨mul_nonneg ha (pow_nonneg hc _),
    (mul_le_mul hb (pow_le_one₀ hc hd) (pow_nonneg hc _) zero_le_one).trans_eq (one_mul _)⟩

theorem self_form {t d : ℕ} (hd : 3 ≤ d) :
    selfProb t d = 1 - ((t:ℝ) + d * (50-t)) * (t:ℝ)^(d-1) / 50^d := by
  unfold selfProb ltTwo rate
  rw [ite_eq_left hd]
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  simp only [Nat.add_sub_cancel,div_pow,pow_succ]
  field_simp

theorem near_form {t d : ℕ} (hd : 3 ≤ d) :
    nearProb t d = 1 - ((t:ℝ) + ((d-1:ℕ):ℝ) * (50-t)) * (t:ℝ)^(d-1) / 50^d := by
  unfold nearProb ltTwo rate
  rw [ite_eq_left hd]
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1+1 := ⟨d-2,by omega⟩
  simp only [Nat.add_sub_cancel,div_pow,pow_succ]
  field_simp

theorem numF_eq {t : ℕ} (ht : t ≤ 50) (d i : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (eq : x = 1 - ((t:ℝ) + ((d-i:ℕ):ℝ)*(50-t))*(t:ℝ)^(d-1)/50^d) :
    (numF t d i : ℝ) = x * 50^d := by
  have h : (((t:ℝ) + ((d-i:ℕ):ℝ)*(50-t))*(t:ℝ)^(d-1)) ≤ 50^d :=
    (div_le_one (by positivity)).mp (by linarith)
  have hn : (t+(d-i)*(50-t))*t^(d-1) ≤ 50^d := by
    have h' : (((t+(d-i)*(50-t))*t^(d-1) : ℕ):ℝ) ≤ ((50^d : ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_pow,Nat.cast_pow]
      norm_num
      exact h
    exact_mod_cast h'
  unfold numF
  rw [Nat.cast_sub hn,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,
    Nat.cast_pow,Nat.cast_pow,eq]
  norm_num
  field_simp

theorem accu_le {t : ℕ} (ht : t ≤ 50) (d : ℕ) :
    (accu t d : ℝ) ≤ 10^110 * ∏ i ∈ range d, factor t i := by
  induction d with
  | zero => simp [accu]; norm_num
  | succ d ih =>
    rw [prod_range_succ,← mul_assoc,accu]
    by_cases hd : 3 ≤ d
    · rw [ite_eq_left hd]
      have hs := numF_eq ht d 0 (self_mem ht d).1 (by simpa using self_form (t := t) hd)
      have hn := numF_eq ht d 1 (near_mem ht d).1 (near_form hd)
      have hh : (((accu t d * numF t d 0 * numF t d 1 ^ d) / (50^d * (50^d)^d) : ℕ):ℝ)
          * (50^d * (50^d)^d) ≤ (accu t d : ℝ) * (numF t d 0:ℝ) * (numF t d 1:ℝ)^d := by
        exact_mod_cast Nat.div_mul_le_self (accu t d * numF t d 0 * numF t d 1 ^ d) (50^d * (50^d)^d)
      rw [hs,hn] at hh
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (factor_mem ht d).1)
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 50^d * (50^d)^d by positivity)
      refine hh.trans (le_of_eq ?_)
      unfold factor
      ring
    · simp only [hd,↓reduceIte,factor,selfProb,nearProb,one_pow,mul_one]
      exact ih

end
end WoW389
#print axioms WoW389.accu_le
