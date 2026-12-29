import ProfileRound
import ProfileDelay
import Mathlib.Tactic.FieldSimp

namespace BuchstabGrid

noncomputable def sampled (v : ℝ → ℝ) (j : ℕ) := scale * v ((j:ℝ)/width)

theorem rescale {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (v : ℝ → ℝ)
    (hv : Delay v) (h : m ≤ a) :
    v (a/m)/(a+1) ≤ v ((m+a+1)/m) - v ((m+a)/m) ∧
    v ((m+a+1)/m) - v ((m+a)/m) ≤ v ((a+1)/m)/a := by
  obtain ⟨hl,hu⟩ := hv.bounds (a := a/m) (b := (a+1)/m)
    (by rwa [le_div_iff₀ hm,one_mul]) (div_le_div_of_nonneg_right (by linarith) hm.le)
  rw [show (m+a+1)/m = (a+1)/m+1 by field_simp;ring,
      show (m+a)/m = a/m+1 by field_simp;ring]
  constructor
  · apply le_trans _ hl
    apply le_of_eq
    field_simp
    ring
  apply hu.trans
  apply le_of_eq
  field_simp
  ring

theorem enclose {v : ℝ → ℝ} (hv : Delay v) : Enclosure (sampled v) := by
  have hm : (0:ℝ) < width := by norm_num [width]
  apply rounding
  · intro i hi
    have hs : (i:ℝ) ≤ width := by exact_mod_cast hi
    unfold sampled
    rw [Nat.cast_add,hv.base,mul_one]
    · rw [le_div_iff₀ hm]; linarith [Nat.cast_nonneg (α:=ℝ) i]
    · rw [div_le_iff₀ hm]; linarith
  intro j hj _
  have h : (width:ℝ) ≤ j := by exact_mod_cast hj
  have he := rescale (lt_of_lt_of_le hm h) hm v hv h
  have hs : (0:ℝ) ≤ scale := by positivity
  simp only [sampled,Nat.cast_add,Nat.cast_one,← mul_sub]
  constructor
  · simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_left he.1 hs
  simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_left he.2 hs

theorem beta {v : ℝ → ℝ} (hv : Delay v) :
    2.469702682589280 ≤ v (309/50)-1 ∧ v (309/50)-1 ≤ 2.469937371262103 := by
  have he := endpoint (enclose hv)
  unfold sampled at he
  rw [show (↑(61800:ℕ):ℝ) / (width:ℝ) = 309/50 by norm_num [width]] at he
  norm_num [scale] at he
  constructor <;> linarith only [he.1,he.2]

#print axioms enclose
#print axioms beta
end BuchstabGrid
