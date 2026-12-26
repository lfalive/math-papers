import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Section 20. The possible sizes of the three layers opposite
    a distinguished four-point layer. -/
namespace TenPoints

variable {D : Type}

/-- Width vanishes on a singleton. A segment has zero width in one
    direction and strictly positive width in another. -/
structure Width (n : ℕ) (f : D → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ f d
  pos : 0 < n
  zero : n ≤ 2 → ∃ d, f d = 0
  size : n = 1 → ∀ d, f d = 0
  span : n = 2 → ∃ d, 0 < f d

variable {n₁ n₂ n₃ : ℕ} {x y z : D → ℝ} {b c : ℝ}

theorem possibilities (hx : Width n₁ x) (hy : Width n₂ y) (hz : Width n₃ z)
    (h : n₁ + n₂ + n₃ = 6) (hb : 0 < b) (hc : 0 < c)
    (hw : ∀ d, 0 < x d + y d ∧ 0 < y d + z d)
    (he : ∀ d, c * (x d + y d) = b * (y d + z d)) :
    (n₁ = 1 ∧ n₂ = 4 ∧ n₃ = 1 ∨ n₁ = 2 ∧ n₂ = 2 ∧ n₃ = 2) ∧
    b = c ∧ ∀ d, x d = z d := by
  have h₁ := hx.pos
  have h₂ := hy.pos
  have h₃ := hz.pos
  have k : 2 ≤ n₂ := by
    by_contra! hh
    have hy0 := hy.size (by omega)
    rcases (show n₁ ≤ 2 ∨ n₃ ≤ 2 by omega) with hh'|hh'
    · obtain ⟨d,hd⟩ := hx.zero hh'
      linarith [(hw d).1,hy0 d]
    · obtain ⟨d,hd⟩ := hz.zero hh'
      linarith [(hw d).2,hy0 d]
  have l : n₁ ≤ 2 := by
    by_contra! hh
    obtain ⟨d,hd⟩ := hy.zero (by omega)
    linarith [(hw d).2,hz.size (by omega : n₃ = 1) d]
  have r : n₃ ≤ 2 := by
    by_contra! hh
    obtain ⟨d,hd⟩ := hy.zero (by omega)
    linarith [(hw d).1,hx.size (by omega : n₁ = 1) d]
  obtain ⟨u,hu⟩ := hx.zero l
  obtain ⟨v,hv⟩ := hz.zero r
  have hu' : 0 < y u := by linarith [(hw u).1]
  have hv' : 0 < y v := by linarith [(hw v).2]
  have hbc : b = c := by
    apply le_antisymm
    · apply (mul_le_mul_iff_left₀ hu').mp
      have hu'' := he u
      rw [hu] at hu''
      linarith [mul_nonneg hb.le (hz.nonneg u)]
    · apply (mul_le_mul_iff_left₀ hv').mp
      have hv'' := he v
      rw [hv] at hv''
      linarith [mul_nonneg hc.le (hx.nonneg v)]
  have hxz (d : D) : x d = z d := by
    have hd := he d
    rw [hbc] at hd
    linarith [mul_left_cancel₀ hc.ne' hd]
  refine ⟨?_,hbc,hxz⟩
  by_cases h' : n₁ = 1
  · have hv' : n₃ ≠ 2 := by
      intro ht
      obtain ⟨d,hd⟩ := hz.span ht
      linarith [hx.size h' d,hxz d]
    omega
  · have hv' : n₃ ≠ 1 := by
      intro ht
      obtain ⟨d,hd⟩ := hx.span (by omega)
      linarith [hz.size ht d,hxz d]
    omega

end TenPoints

#print axioms TenPoints.possibilities
