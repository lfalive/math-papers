import ExceptionalMargins
namespace RoughResponse
open BuchstabGrid

structure Central (η M S T : ℝ) (v r : ℝ → ℝ) : Prop where
  hv : Delay v
  hr : Dickman r
  nn : ∀ a, 0 ≤ r a
  lo : -1 ≤ η
  hi : η ≤ 1
  mass : |M - (v 5+η*r 4)/3| ≤ 1/1000
  five : |S + (r 4+η*v 5)/3| ≤ 1/1000
  six : |T + (r 5+η*v 6)/3| ≤ 1/1000

variable {η M S T B c e : ℝ} {v r : ℝ → ℝ}

theorem upper (h : Central η M S T v r) : M < 0.952 := by
  have hm := (abs_le.mp h.mass).2
  have hb := (bounds56 h.hv).1
  have hr := (high h.hr).1
  have hu := mul_le_mul_of_nonneg_right h.hi (h.nn 4)
  linarith only [hm,hb,hr,hu]

theorem strip (h : Central η M S T v r) (he : 0.98 ≤ η) :
    M/6 + 0.004 < S - T := by
  obtain ⟨a,b⟩ := bounds56 h.hv
  have hg : 0.55 ≤ v 6 - v 5 := by linarith
  have hw := mul_le_mul he hg (by norm_num) (by linarith : 0 ≤ η)
  linarith only [hw,upper h,(abs_le.mp h.five).1,(abs_le.mp h.six).2,(high h.hr).1,h.nn 5]

theorem signed (h : Central η M S T v r) (he : 0.16 ≤ |η|) :
    M/6 + 0.01 < |T| := by
  have hu := upper h
  have hb := (bounds56 h.hv).2.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.six
  rcases le_abs.mp he with h' | h'
  · have hw := mul_le_mul h' hb (by norm_num) (by linarith : 0 ≤ η)
    linarith only [neg_le_abs T,hu,h₂,h.nn 5,hw]
  · have hw := mul_le_mul h' hb (by norm_num) (by linarith : 0 ≤ -η)
    linarith only [le_abs_self T,hu,h₁,(high h.hr).2.1,hw]

theorem composite (hr : Dickman r) (he : η ≤ -0.70)
    (hb : |B - (v (309/50)-1-η*(1-r (259/50)))| ≤ 0.005)
    (hc : |c - (v (309/50)-1)| ≤ 0.005) (hd : e ≤ 0.005) :
    c + 0.67 + e < B := by
  have h₁ : 0.70 ≤ -η := by linarith
  have h₂ : 119/120 ≤ 1 - r (259/50) := by linarith only [(high hr).2.2]
  have hw := mul_le_mul h₁ h₂ (by norm_num) (by linarith : 0 ≤ -η)
  linarith only [hw,(abs_le.mp hb).1,(abs_le.mp hc).2,hd]

#print axioms upper
#print axioms strip
#print axioms signed
#print axioms composite
end RoughResponse
