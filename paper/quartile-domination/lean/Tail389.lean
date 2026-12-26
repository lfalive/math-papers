import Factors389
open Finset
namespace WoW389
noncomputable section

def tail (d : ℕ) := ((d:ℝ)+1)^2 * (43/50 : ℝ)^(d-1)
theorem tail_step {d : ℕ} (hd : 90 ≤ d) : tail (d+1) ≤ (9/10)*tail d := by
  have h : (90:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ((d:ℝ)+2)^2*(43/50) ≤ 9/10*((d:ℝ)+1)^2 := by
    nlinarith [sq_nonneg ((d:ℝ)-90)]
  unfold tail
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
  conv_lhs => rhs; arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ d by omega)]
  rw [pow_succ]
  convert mul_le_mul_of_nonneg_right h1 (show 0 ≤ (43/50:ℝ)^(d-1) by positivity) using 1 <;> ring

theorem tail_small {d : ℕ} (hd : 90 ≤ d) : tail d ≤ 1/40 := by
  induction d,hd using Nat.le_induction with
  | base => norm_num [tail]
  | succ d hd ih => linarith [tail_step hd]

theorem slack_pow (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    1-x^n ≤ n*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx hx' (n := n))) (sub_nonneg.mpr hx')]

theorem factor_low {t d : ℕ} (ht : t ≤ 43) (hd : 90 ≤ d) :
    1-tail d ≤ factor t d := by
  have ht' : t ≤ 50 := by omega
  have h3 : 3 ≤ d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast h3
  obtain ⟨hr,hr'⟩ := rate_mem ht'
  have hr'' : rate t ≤ 43/50 := by
    unfold rate
    have : (t:ℝ) ≤ 43 := by exact_mod_cast ht
    linarith
  have hall : 1-selfProb t d ≤ ((d:ℝ)+1)*(43/50:ℝ)^(d-1) := by
    simp only [selfProb,h3,↓reduceIte,sub_sub_cancel,ltTwo]
    have hh : (rate t)^d = rate t^(d-1)*rate t := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ d by omega)]
    rw [hh]
    calc
      _ = (rate t + d*(1-rate t))*rate t^(d-1) := by ring
      _ ≤ _ := mul_le_mul (by nlinarith) (pow_le_pow_left₀ hr hr'' _)
        (pow_nonneg hr _) (by positivity)
  have hs : 1-nearProb t d ≤ 1-selfProb t d := by
    simp only [nearProb,selfProb,h3,↓reduceIte,sub_sub_cancel]
    have eq := ltTwo_step t (d-1)
    rw [Nat.sub_add_cancel (show 1 ≤ d by omega)] at eq
    linarith [mul_nonneg (sub_nonneg.mpr hr') (pow_nonneg hr (d-1))]
  have pow := slack_pow _ (near_mem ht' d).1 (near_mem ht' d).2 d
  have hh := mul_le_mul_of_nonneg_left (hs.trans hall) (show (0:ℝ) ≤ d by positivity)
  have h1 := mul_nonneg (sub_nonneg.mpr (self_mem ht' d).2)
    (sub_nonneg.mpr (pow_le_one₀ (near_mem ht' d).1 (near_mem ht' d).2 (n := d)))
  unfold tail factor
  linarith

theorem factor_prefix {t b : ℕ} (ht : t ≤ 43)
    (hb : 3 * 10^110 * b^63 ≤ 2 * accu t 90 * 1000^63) {d : ℕ} (hd : 90 ≤ d) :
    ((b:ℝ)/1000)^63 * (1+20*tail d) ≤ ∏ i ∈ range d, factor t i := by
  induction d,hd using Nat.le_induction with
  | base =>
    have hc : (3:ℝ) * 10^110 * (b:ℝ)^63 ≤ 2 * (accu t 90:ℝ) * 1000^63 := by
      exact_mod_cast hb
    have hz := accu_le (t := t) (by omega) 90
    have ht0 := tail_small (d := 90) le_rfl
    have hm := mul_le_mul_of_nonneg_left ht0 (show 0 ≤ (b:ℝ)^63 by positivity)
    rw [div_pow]
    linarith
  | succ d hd ih =>
    rw [prod_range_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (factor_mem (t:=t) (by omega) d).1)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn : 0 ≤ tail d := by unfold tail; positivity
    have hp := mul_le_mul_of_nonneg_left (factor_low ht hd)
      (show 0 ≤ 1+20*tail d by positivity)
    linarith only [hp,hn,tail_step hd,mul_le_mul_of_nonneg_right (tail_small hd) hn]

theorem factor_total {t b : ℕ} (ht : t ≤ 43)
    (hb : 3 * 10^110 * b^63 ≤ 2 * accu t 90 * 1000^63) (d : ℕ) :
    ((b:ℝ)/1000)^63 ≤ ∏ i ∈ range d, factor t i := by
  let n := max d 90
  have hn : 90 ≤ n := le_max_right _ _
  have h1 := factor_prefix ht hb hn
  have hz : 0 ≤ tail n := by unfold tail; positivity
  have h2 : ((b:ℝ)/1000)^63 ≤ ∏ i ∈ range n, factor t i :=
    le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) h1
  refine h2.trans ?_
  have he := prod_sdiff (f := factor t) (range_mono (show d ≤ n from le_max_left _ _))
  have he' : ∀ i, 0 ≤ factor t i := fun i => (factor_mem (t:=t) (by omega) i).1
  rw [← he]
  apply mul_le_of_le_one_left (prod_nonneg fun i _ => he' i)
  exact prod_le_one₀ (fun i _ => he' i) (fun i _ => (factor_mem (t:=t) (by omega) i).2)
end
end WoW389
#print axioms WoW389.factor_total
