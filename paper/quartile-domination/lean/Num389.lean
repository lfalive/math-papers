import Raw389
import Tickets389

/-! Interpretation of the exact integer witnesses.
The denominator den d counts 700 labels on each of d coordinates. -/
namespace WoW389.Grid
noncomputable section

def frac (n : ℕ) := (n:ℝ) / scale
def decode (w : Ticket) : Lens := ⟨frac w.bonus,w.exponent,frac w.ratio,frac w.gain⟩

theorem den_cast (d : ℕ) : (den d:ℝ) = (700:ℝ)^d := by
  simp [den]

theorem den_pos (d : ℕ) : 0 < (den d:ℝ) := by
  rw [den_cast]; positivity

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem frac_pos {n : ℕ} (h : 0 < n) : 0 < frac n :=
  div_pos (by exact_mod_cast h) scale_pos

theorem frac_mono : Monotone frac :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

theorem frac_nn (a : ℕ) : 0 ≤ frac a :=
  div_nonneg (by positivity) scale_pos.le

theorem num_eq {t : ℕ} (ht : t ≤ 700) (d i : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (eq : x = 1 - ((t:ℝ) + ((d-i:ℕ):ℝ)*(700-t))*(t:ℝ)^(d-1)/700^d) :
    (num t d i:ℝ) = x * (den d:ℝ) := by
  have h : (((t:ℝ)+((d-i:ℕ):ℝ)*(700-t))*(t:ℝ)^(d-1)) ≤ 700^d :=
    (div_le_one (by positivity)).mp (by linarith)
  have hn : (t+(d-i)*(700-t))*t^(d-1) ≤ den d := by
    have h' : (((t+(d-i)*(700-t))*t^(d-1) : ℕ):ℝ) ≤ (den d:ℝ) := by
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_pow,den_cast]
      norm_num
      exact h
    exact_mod_cast h'
  unfold num
  rw [Nat.cast_sub hn,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,
    Nat.cast_pow,den_cast,eq]
  norm_num
  field_simp

theorem num_low {t d : ℕ} (ht : t ≤ 700) (hd : 1 ≤ d) :
    (num t d 0:ℝ) = (1-ltTwo t d) * (den d:ℝ) := by
  refine num_eq ht _ _ (sub_nonneg.mpr (two_mem ht d).2) ?_
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  simp only [ltTwo,rate,Nat.add_sub_cancel,Nat.sub_zero,div_pow,pow_succ]
  field_simp

theorem num_self {t d : ℕ} (ht : t ≤ 700) (hd : 3 ≤ d) :
    (num t d 0:ℝ) = selfProb t d * (den d:ℝ) :=
  num_eq ht _ _ (self_mem ht d).1 (by simpa using self_form (t := t) hd)

theorem num_near {t d : ℕ} (ht : t ≤ 700) (hd : 3 ≤ d) :
    (num t d 1:ℝ) = nearProb t d * (den d:ℝ) :=
  num_eq ht _ _ (near_mem ht d).1 (near_form hd)

theorem norm_rate (t d : ℕ) : rate t ^ d * (den d:ℝ) = (t:ℝ) ^ d := by
  rw [rate,div_pow,den_cast,div_mul_cancel₀ _ (by positivity)]

theorem norm_lift (t : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    rate t * rate 574 ^ (d-1) * (den d:ℝ) = t * (574:ℝ)^(d-1) := by
  have he : (den d:ℝ) = den (d-1) * (700:ℝ) := by
    rw [den_cast,den_cast,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [he,← mul_assoc, mul_assoc (rate t),norm_rate,rate]
  push_cast
  ring

theorem bonus_paid (d B : ℕ) (h : 69*B + 2*min 23 d*scale ≤ 69*scale) :
    frac B ≤ credit d := by
  have h' : 69*(B:ℝ) + 2*(min 23 d:ℕ)*(scale:ℝ) ≤ 69*scale := by exact_mod_cast h
  rw [frac,div_le_iff₀ scale_pos,credit]
  linarith only [h']

theorem bonus_good {t d : ℕ} (ht : t ≤ 700) (hd : 3 ≤ d) (B : ℕ)
    (h : B * (den (d-1)-574^(d-1)) ≤ scale * num t (d-1) 0) :
    frac B * (1-rate 574^(d-1)) ≤ 1-ltTwo t (d-1) := by
  have h' : (B:ℝ) * (((den (d-1)-574^(d-1):ℕ):ℝ)) ≤ (scale:ℝ) * num t (d-1) 0 :=
    by exact_mod_cast h
  have he : 574^(d-1) ≤ den (d-1) := Nat.pow_le_pow_left (by decide : 574 ≤ 700) _
  rw [Nat.cast_sub he,Nat.cast_pow,← norm_rate,
    num_low ht (by omega : 1 ≤ d-1)] at h'
  rw [frac,div_mul_eq_mul_div,div_le_iff₀ scale_pos]
  apply le_of_mul_le_mul_right _ (den_pos (d-1))
  linarith only [h']

theorem gate {t d : ℕ} (ht : t ≤ 700) (hd : 3 ≤ d) (R B : ℕ)
    (h : R * num t d 1 ≤ scale * num t d 1 + t * B * 574^(d-1)) :
    frac R * nearProb t d ≤ boosted t d (frac B) := by
  have h' : (R:ℝ) * num t d 1 ≤ (scale:ℝ) * num t d 1 + (t:ℝ)*B*(574:ℝ)^(d-1) :=
    by exact_mod_cast h
  rw [num_near ht hd,mul_right_comm (t:ℝ),← norm_lift t hd] at h'
  have hs := scale_pos
  unfold boosted frac
  field_simp
  apply le_of_mul_le_mul_right _ (den_pos d)
  linarith only [h']

#print axioms gate
end
end WoW389.Grid
