import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory
namespace BuchstabGrid

/-- The nonnegative delay solution for v(t) = t ω(t), only on [1,∞). -/
structure Delay (v : ℝ → ℝ) : Prop where
  base : ∀ a, 1 ≤ a → a ≤ 2 → v a = 1
  pos : ∀ a, 1 ≤ a → 0 ≤ v a
  int : ∀ a b, 1 ≤ a → a ≤ b → IntervalIntegrable (fun t => v t/t) volume a b
  diff : ∀ a b, 1 ≤ a → a ≤ b → v (b+1)-v (a+1) = ∫ t in a..b, v t/t

variable {v : ℝ → ℝ} (hv : Delay v)
include hv
theorem Delay.grow {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) : v a ≤ v b := by
  have he := hv.diff (a-1) (b-1) (by linarith) (by linarith)
  rw [sub_add_cancel,sub_add_cancel] at he
  rw [← sub_nonneg,he]
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t ht
  have hu : 1 ≤ t := by linarith [ht.1]
  exact div_nonneg (hv.pos t hu) (by linarith)

theorem Delay.mono {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) : v a ≤ v b := by
  rcases le_total 2 a with he|he
  · exact hv.grow he hb
  rw [hv.base a ha he]
  rcases le_total 2 b with hg|hg
  · rw [← hv.base 2 (by norm_num) le_rfl]
    exact hv.grow le_rfl hg
  rw [hv.base b (ha.trans hb) hg]

theorem Delay.bounds {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    (b-a)*(v a/b) ≤ v (b+1)-v (a+1) ∧
    v (b+1)-v (a+1) ≤ (b-a)*(v b/a) := by
  have h := hv.int _ _ ha hb
  have hl : (∫ _ : ℝ in a..b, v a/b) ≤ ∫ t in a..b, v t/t := by
    refine intervalIntegral.integral_mono_on hb intervalIntegrable_const h ?_
    intro t ht
    exact div_le_div₀ (hv.pos t (ha.trans ht.1)) (hv.mono ha ht.1) (by linarith [ht.1]) ht.2
  have hu : (∫ t in a..b, v t/t) ≤ ∫ _ : ℝ in a..b, v b/a := by
    refine intervalIntegral.integral_mono_on hb h intervalIntegrable_const ?_
    intro t ht
    exact div_le_div₀ (hv.pos b (ha.trans hb)) (hv.mono (ha.trans ht.1) ht.2) (by linarith) ht.1
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  rw [hv.diff _ _ ha hb]
  exact ⟨hl,hu⟩

#print axioms Delay.mono
#print axioms Delay.bounds
end BuchstabGrid
