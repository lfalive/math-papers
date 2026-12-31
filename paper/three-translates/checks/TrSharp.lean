import TrEnvelope

/-! Rational constants for the exact three-translate bound. -/
namespace ThreeWindows
open Finset
noncomputable section

variable {N : ℕ} {B : Finset ℕ} {Y : ℝ}

def estimate (b d : ℝ) : ℝ := mainCap*b + globalCap*excess - mainCap^2*d/2

theorem estimates :
    estimate 1 0 < 4 ∧
    estimate (2733578/1000000) ratio < 9999998/1000000 ∧
    estimate (3683002247/1000000000) ratio < 13496734/1000000 := by
  norm_num [estimate,ratio,mainCap,globalCap,excess]

theorem Bounds.select (h : Bounds N B Y) {l : ℕ} {b d R : ℝ} (hl : l ≤ span N)
    (hd : d * N ≤ l) (hm : (B.card:ℝ) ≤ b*Y)
    (hh : 75/4*(mainCap*width N*Y/N)*l ≤
      mass (N+width N) (capped B (width N) (mainCap*width N*Y/N)))
    (hr : estimate b d ≤ R) :
    ∃ A, A.card = width N ∧ Valid N B Y R A := by
  have hn := h.large
  have hn' : 0 < N := by omega
  have hw' : 0 < width N := by unfold width; omega
  have hy : 0 < Y := by linarith only [h.size]
  have hc : 0 < mainCap := by norm_num [mainCap]
  have he : 0 ≤ globalCap := by norm_num [globalCap]
  obtain ⟨A,hA,hk,hf⟩ := fixed_select h.support
    (by positivity : 0 < mainCap*width N*Y/N) (fun x => (h.envelopes x).1) hl hh
  refine ⟨A,hk,?_,?_,?_⟩
  · intro a ha
    have ha' := mem_range.mp (hA ha)
    unfold width span at ha'
    omega
  · rw [hk]
    linarith only [(sizes hn).1,mul_le_mul_of_nonneg_left h.size
      (Nat.cast_nonneg (α := ℝ) (width N))]
  rw [hk]
  have hx := h.clipping
  rw [profile_mass h.support] at hx
  exact (envelope_scale hn' hy.le hc.le he hd hm hx hf).trans
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

theorem Bounds.sharp (h : Bounds N B Y) {b R : ℝ}
    (hm : (B.card:ℝ) ≤ b*Y) (hR : 4 ≤ R) (hr : estimate b ratio ≤ R) :
    ∃ A, A.card = width N ∧ Valid N B Y R A := by
  rcases le_total Y (B.card:ℝ) with hh|hh
  · exact h.select le_rfl (span_size h.large).1 hm (h.bulk hh) hr
  apply h.select (Nat.zero_le _) (by simp : (0:ℝ)*N ≤ (0:ℕ))
    (by simpa only [one_mul] using hh : (B.card:ℝ) ≤ 1*Y) _ (estimates.1.le.trans hR)
  rw [Nat.cast_zero,mul_zero]
  have hn := h.large
  have hy : 0 ≤ Y := by linarith only [h.size]
  have hc : 0 ≤ mainCap := by norm_num [mainCap]
  apply sum_nonneg
  intro x _
  exact le_min (Nat.cast_nonneg _) (by positivity)

theorem sharp_sufficient (h : Bounds N B Y)
    (hm : (B.card:ℝ) ≤ 2733578/1000000*Y) :
    ∃ A, A.card = width N ∧ Valid N B Y 10 A :=
  h.sharp hm (by norm_num) (by linarith only [estimates.2.1])

theorem sharp_uniform (h : Bounds N B Y) :
    ∃ A, A.card = width N ∧ Valid N B Y (13496734/1000000) A :=
  h.sharp h.total (by norm_num) estimates.2.2.le

end
end ThreeWindows

#print axioms ThreeWindows.estimates
#print axioms ThreeWindows.Bounds.select
#print axioms ThreeWindows.Bounds.sharp
#print axioms ThreeWindows.sharp_sufficient
#print axioms ThreeWindows.sharp_uniform
