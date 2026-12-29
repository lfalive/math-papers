import Mathlib

namespace DigitRows

/-- A shared part of two denominators costs only one copy of the factor
in the reciprocal spacing on the circle. -/
theorem spacing (a b k : ℤ) (f v w V : ℕ)
    (hf : 0 < f) (hv : 0 < v) (hw : 0 < w) (hV : v ≤ 2*V) (hW : w ≤ 2*V)
    (hne : (a:ℝ)/(f*v) - (b:ℝ)/(f*w) - k ≠ 0) :
    1 ≤ (4*(f:ℝ)*V^2)*|(a:ℝ)/(f*v) - (b:ℝ)/(f*w) - k| := by
  let u : ℤ := a*w - b*v - k*f*v*w
  have hu : (u:ℝ) = (f:ℝ)*v*w*((a:ℝ)/(f*v) - (b:ℝ)/(f*w) - k) := by
    dsimp [u]
    push_cast
    field_simp
  have hz : u ≠ 0 := by
    have hz' : (u:ℝ) ≠ 0 := hu.symm ▸ mul_ne_zero (by positivity) hne
    exact_mod_cast hz'
  have hl : (1 : ℝ) ≤ |(u:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |u| from Int.one_le_abs hz)
  have hs : (f:ℝ)*v*w ≤ 4*f*V^2 := by
    have hs₁ : (v:ℝ) ≤ 2*V := by exact_mod_cast hV
    have hs₂ : (w:ℝ) ≤ 2*V := by exact_mod_cast hW
    calc
      _ ≤ f*(2*V:ℝ)*(2*V) := by gcongr
      _ = _ := by ring
  rw [hu,abs_mul,abs_of_pos (by positivity : 0 < (f:ℝ)*v*w)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))

/-- Polynomial exponent budget. x is the common modulus exponent, d the
sieve level and v the part of the conductor relatively prime to that modulus. -/
theorem levels {x d v : ℝ} (hvd : v ≤ d)
    (hv : 1/1000 ≤ v) (h : x+d ≤ 4998/10000) (hX : x ≤ 267/10000) :
    1-v ≤ 999/1000 ∧ x+v+1/2 ≤ 4998/10000+1/2 ∧
    1+(x-1/10)/2 < 97/100 ∧ d+1/5+(d+x)/2 < 1-x-1/20 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem ratios :
    (2/75 : ℝ) < 267/10000 ∧ 473/1000 + 267/10000 ≤ (4998/10000 : ℝ) ∧
    (2/420 : ℝ) < 48/10000 ∧ 495/1000 + 48/10000 ≤ (4998/10000 : ℝ) ∧
    (973/1000 : ℝ) < 1-2/75 ∧ 3*324/1000 < (973/1000 : ℝ) ∧
    (994/1000 : ℝ) < 1-2/420 ∧ 3*331/1000 < (994/1000 : ℝ) := by norm_num

theorem truncation :
    (5/2:ℝ)*(2*28/1000+35/1000) < 1/4 ∧
    (267/10000:ℝ)+2/1000-35/1000 < -1/200 ∧
    (3:ℝ)*(2*82/1000+15/100) < 1 ∧
    (82/1000:ℝ)-15/100+55/1000 < -1/100 ∧
    (55/2000:ℝ)>267/10000 ∧ (267/10000:ℝ)+55/1000 < 82/1000 := by norm_num

end DigitRows
#print axioms DigitRows.truncation
#print axioms DigitRows.spacing
#print axioms DigitRows.levels
#print axioms DigitRows.ratios
