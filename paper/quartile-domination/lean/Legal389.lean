import Num389

/-! Local correctness of each integer ticket. -/
namespace WoW389.Grid
noncomputable section

set_option maxRecDepth 4096

theorem check_power {t d : ℕ} (ht : t ≤ 700) (hd : 3 ≤ d) (Q r : ℕ)
    (h : Q^128 * (den d)^r ≤ num t d 1 ^ r * scale^128) :
    frac Q ^ 128 ≤ nearProb t d ^ r := by
  have h' : (Q:ℝ)^128 * (den d:ℝ)^r ≤ (num t d 1:ℝ)^r * (scale:ℝ)^128 :=
    by exact_mod_cast h
  rw [num_near ht hd,mul_pow,mul_right_comm] at h'
  rw [frac,div_pow,div_le_iff₀ (pow_pos scale_pos _)]
  apply le_of_mul_le_mul_right _ (pow_pos (den_pos d) r)
  linarith only [h']

theorem check_tangent (A r R : ℕ) (hr : r ≤ 128)
    (h : r^r * 271829^(128-r) * scale^128 ≤ R^r * A^(128-r) * 128^r * 100000^(128-r)) :
    coefficient r ^ r * ceiling ^ (128-r) ≤ frac R ^ r * frac A ^ (128-r) := by
  have h' : (r:ℝ)^r * (271829:ℝ)^(128-r) * (scale:ℝ)^128 ≤
      (R:ℝ)^r * (A:ℝ)^(128-r) * (128:ℝ)^r * (100000:ℝ)^(128-r) := by exact_mod_cast h
  unfold coefficient ceiling frac
  rw [div_pow,div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,
    ← pow_add,Nat.add_sub_of_le hr]
  have hs := scale_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc]
  exact h'

theorem permitted_sound {t d A : ℕ} (ht : t ≤ 700) (hd : 3 ≤ d)
    {w : Ticket} (h : Permitted t d A w) :
    Legal t d (frac A) (decode w) ∧ 0 < selfProb t d := by
  obtain ⟨hs,hp,hg,hr,hr',hR,hQ,he,hl,hh⟩ := h
  have h' : 0 < (num t d 0:ℝ) := by exact_mod_cast hs
  rw [num_self ht hd] at h'
  refine ⟨?_,pos_of_mul_pos_left h' (den_pos d).le⟩
  exact ⟨⟨frac_nn _,bonus_paid d _ hp,bonus_good ht hd _ hg⟩,
    hr,hr',frac_pos hR,frac_pos hQ,gate ht hd _ _ he,
    check_power ht hd _ _ hl,check_tangent A _ _ hr' hh⟩

theorem charge_sound {t d : ℕ} (ht : t ≤ 700) (hd : 3 ≤ d) (b : ℕ) (w : Ticket) :
    frac (charge t d b w) ≤ selfProb t d * (decode w).gain ^ d := by
  have he := Nat.div_mul_le_self (scale*num t d 0*w.gain^d) (den d * scale^d)
  have h := (Nat.mul_le_mul_right _ (min_le_right b _)).trans he
  have h' : (charge t d b w:ℝ) * ((den d:ℝ) * (scale:ℝ)^d) ≤
      (scale:ℝ) * num t d 0 * (w.gain:ℝ)^d := by exact_mod_cast h
  rw [num_self ht hd] at h'
  have hs := scale_pos
  change frac _ ≤ selfProb t d * (frac w.gain)^d
  rw [frac,frac,div_pow,← mul_div_assoc,div_le_div_iff₀ hs (pow_pos hs _)]
  apply le_of_mul_le_mul_right _ (den_pos d)
  linarith only [h']

theorem cutoff_sound {t b : ℕ} (ht : t ≤ 700)
    (h : b * den 63 * den 63 ^ 63 ≤ scale * num t 63 0 * num t 63 1 ^ 63) :
    frac b ≤ raw t 63 := by
  have h' : (b:ℝ) * den 63 * (den 63:ℝ) ^ 63 ≤
      (scale:ℝ) * num t 63 0 * (num t 63 1:ℝ) ^ 63 := by exact_mod_cast h
  rw [num_self ht (by decide : 3 ≤ 63),num_near ht (by decide : 3 ≤ 63),mul_pow] at h'
  rw [frac,div_le_iff₀ scale_pos,raw]
  apply le_of_mul_le_mul_right _ (mul_pos (den_pos 63) (pow_pos (den_pos 63) 63))
  linarith only [h']

#print axioms permitted_sound
#print axioms charge_sound
#print axioms cutoff_sound
end
end WoW389.Grid
