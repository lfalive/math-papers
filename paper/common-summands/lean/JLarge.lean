import JScale

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ShiftBatch

def M (n : ℕ) : ℝ := twins * n / (32*(log n)^2)
def δ (n : ℕ) : ℝ := twins / (64*log n)

lemma cap (n : ℕ) (hn : 4 ≤ n) (hp : (n.primesLE.card:ℝ) * log n ≤ 2*n) :
    0 < δ n ∧ 0 < M n ∧ δ n*n.primesLE.card ≤ M n := by
  have hp' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have h := twins_pos
  have hL := log_pos hp'
  have hx : 0 < (n:ℝ) := by linarith
  unfold δ M
  refine ⟨by positivity,by positivity,?_⟩
  field_simp
  linarith

lemma gain {n i : ℕ} (hn : 4 ≤ n) (hi : 8*i ≤ n)
    (h : 999/3000*Y (n+2*i) ≤ ((C (n+2*i)).card:ℝ)) :
    5*M n ≤ ((C (n+2*i)).card:ℝ) := by
  have he : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hp : 0 < (n:ℝ) := by linarith
  have hs : (n:ℝ) ≤ ((n+2*i:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n (2*i)
  have hl := log_pos he
  have hy := log_pos (he.trans_le hs)
  have hu : ((n+2*i:ℕ):ℝ) ≤ (n:ℝ)^2 := by
    have ht : ((n+2*i:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (by omega : n+2*i ≤ 2*n)
    have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith
  have hr := log_le_log (hp.trans_le hs) hu
  rw [log_pow,Nat.cast_ofNat] at hr
  have ht := twins_pos
  apply le_trans _ h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight _) (by norm_num))
  have hb : 2*twins*n/(2*log n)^2 ≤ 2*twins*((n+2*i:ℕ):ℝ)/(log (n+2*i:ℕ))^2 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) (by gcongr)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 999/3000))
  unfold M
  field_simp
  norm_num

lemma quota : ∀ᶠ n : ℕ in atTop, ∀ q j : ℕ, (q:ℝ)^30 ≤ n → H n ≤ 2*q*j →
    (n:ℝ)^(1/4:ℝ) ≤ δ n*j := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/5:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).comp tendsto_natCast_atTop_atTop
  have hp := twins_pos
  have hL := (isLittleO_log_rpow_atTop (r:=7/60) (by norm_num)).bound
    (show (0:ℝ) < twins/256 by positivity)
  filter_upwards [ht.eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually hL,
    eventually_ge_atTop 2] with n hd hl hn q j hq hj
  have he : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlog := log_pos he
  rw [Real.norm_of_nonneg hlog.le,Real.norm_of_nonneg (by positivity)] at hl
  have hu := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 1/30)
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)] at hu
  norm_num at hu
  have hc : (H n:ℝ) ≤ 2*(q:ℝ)*j := by exact_mod_cast hj
  have hb : (n:ℝ)^(2/5:ℝ) ≤ 4*q*(j:ℝ) := by
    have := Nat.lt_floor_add_one ((n:ℝ)^(2/5:ℝ))
    unfold H at hc
    linarith only [hd,hc,this]
  have ha := hb.trans (show 4*(q:ℝ)*(j:ℝ) ≤ 4*(n:ℝ)^(1/30:ℝ)*j by gcongr)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^(1/30:ℝ) by positivity)
  unfold δ
  rw [← rpow_add hn0]
  field_simp
  have hs := mul_le_mul_of_nonneg_left hl (show 0 ≤ (n:ℝ)^(1/30+1/4:ℝ) by positivity)
  rw [← mul_assoc, mul_right_comm,← rpow_add hn0,show (1/30+1/4:ℝ)+7/60=2/5 by norm_num] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left ha hp.le]

end ShiftBatch
