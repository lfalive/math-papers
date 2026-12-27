import PLift

/-! Restrict the parallelogram law to DISTINCT ODD primes. -/
namespace PrimeLaw.OddPairs

structure Law (f : ℕ → ℂ) : Prop where
  unit : f 1 = 1
  mult : ∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b
  pair : ∀ p q : ℕ, p.Prime → q.Prime → 2 < q → q < p →
    f (p+q) + f (p-q) = 2 * f p + 2 * f q

variable {f g : ℕ → ℂ}

theorem initial (F : Law f) :
    2 * f 5 = f 2 * f 3 - f 2 + 2 * f 3 ∧
    2 * f 4 = -(f 2 * f 5) - f 2 + 4 * f 3 + 4 * f 5 ∧
    2 * f 7 = f 2 * f 5 + f 4 - 2 * f 3 ∧
    (f 3 = 1 ∨ (f 2 = 0 ∧ f 3 = 0) ∨ (f 2 = 4 ∧ f 3 = 9) ∨
      (f 2 = -2 ∧ f 3 = -3)) := by
  have h0 : f 8 + f 2 = 2 * f 5 + 2 * f 3 := by
    have h := F.pair 5 3 (by decide) (by decide) (by decide) (by decide)
    change f 8 + f 2 = _ at h
    exact h
  have h1 : f 2 * f 5 + f 4 = 2 * f 7 + 2 * f 3 := by
    have h := F.pair 7 3 (by decide) (by decide) (by decide) (by decide)
    change f 10 + f 4 = _ at h
    rw [F.mult 2 5 (by decide)] at h
    exact h
  have h2 : f 2 * f 7 + f 8 = 2 * f 11 + 2 * f 3 := by
    have h := F.pair 11 3 (by decide) (by decide) (by decide) (by decide)
    change f 14 + f 8 = _ at h
    rw [F.mult 2 7 (by decide)] at h
    exact h
  have h3 : f 16 + f 2 * f 5 = 2 * f 13 + 2 * f 3 := by
    have h := F.pair 13 3 (by decide) (by decide) (by decide) (by decide)
    change f 16 + f 10 = _ at h
    rw [F.mult 2 5 (by decide)] at h
    exact h
  have h4 : f 20 + f 2 * f 7 = 2 * f 17 + 2 * f 3 := by
    have h := F.pair 17 3 (by decide) (by decide) (by decide) (by decide)
    change f 20 + f 14 = _ at h
    rw [F.mult 2 7 (by decide)] at h
    exact h
  have h5 : f 22 + f 16 = 2 * f 19 + 2 * f 3 := by
    have h := F.pair 19 3 (by decide) (by decide) (by decide) (by decide)
    change f 22 + f 16 = _ at h
    exact h
  have h6 : f 12 + f 2 = 2 * f 7 + 2 * f 5 := by
    have h := F.pair 7 5 (by decide) (by decide) (by decide) (by decide)
    change f 12 + f 2 = _ at h
    exact h
  have h7 : f 16 + f 2 * f 3 = 2 * f 11 + 2 * f 5 := by
    have h := F.pair 11 5 (by decide) (by decide) (by decide) (by decide)
    change f 16 + f 6 = _ at h
    rw [F.mult 2 3 (by decide)] at h
    exact h
  have h8 : f 18 + f 8 = 2 * f 13 + 2 * f 5 := by
    have h := F.pair 13 5 (by decide) (by decide) (by decide) (by decide)
    change f 18 + f 8 = _ at h
    exact h
  have h9 : f 22 + f 12 = 2 * f 17 + 2 * f 5 := by
    have h := F.pair 17 5 (by decide) (by decide) (by decide) (by decide)
    change f 22 + f 12 = _ at h
    exact h
  have h10 : f 8 * f 3 + f 2 * f 7 = 2 * f 19 + 2 * f 5 := by
    have h := F.pair 19 5 (by decide) (by decide) (by decide) (by decide)
    change f 24 + f 14 = _ at h
    rw [F.mult 8 3 (by decide)] at h
    rw [F.mult 2 7 (by decide)] at h
    exact h
  have h11 : f 18 + f 4 = 2 * f 11 + 2 * f 7 := by
    have h := F.pair 11 7 (by decide) (by decide) (by decide) (by decide)
    change f 18 + f 4 = _ at h
    exact h
  have h12 : f 20 + f 2 * f 3 = 2 * f 13 + 2 * f 7 := by
    have h := F.pair 13 7 (by decide) (by decide) (by decide) (by decide)
    change f 20 + f 6 = _ at h
    rw [F.mult 2 3 (by decide)] at h
    exact h
  have h13 : f 8 * f 3 + f 2 * f 5 = 2 * f 17 + 2 * f 7 := by
    have h := F.pair 17 7 (by decide) (by decide) (by decide) (by decide)
    change f 24 + f 10 = _ at h
    rw [F.mult 8 3 (by decide)] at h
    rw [F.mult 2 5 (by decide)] at h
    exact h
  have h17 : f 30 + f 8 = 2 * f 19 + 2 * f 11 := by
    have h := F.pair 19 11 (by decide) (by decide) (by decide) (by decide)
    change f 30 + f 8 = _ at h
    exact h
  have h18 : f 30 + f 4 = 2 * f 17 + 2 * f 13 := by
    have h := F.pair 17 13 (by decide) (by decide) (by decide) (by decide)
    change f 30 + f 4 = _ at h
    exact h
  have t5 : 2 * f 5 = f 2 * f 3 - f 2 + 2 * f 3 := by
    linear_combination h0 - h1 + h11 + h3 - h7 - h8
  have t4 : 2 * f 4 = -(f 2 * f 5) - f 2 + 4 * f 3 + 4 * f 5 := by
    linear_combination 2*h0 + h1 + h10 + h11 - h13 - h2 + h3 - h5 - h6 - h8 + h9
  have t7 : 2 * f 7 = f 2 * f 5 + f 4 - 2 * f 3 := by linear_combination -h1
  refine ⟨t5,t4,t7,?_⟩
  have A : f 2*f 7 + 3*f 2 - 8*f 3 + 4*f 4 - 8*f 5 = 0 := by
    linear_combination 2*t4 - h1 + h2 - h3 + h5 + h6 - h9 - h17 + h18
  have B : f 3*f 8 + 11*f 2 - 20*f 3 + 10*f 4 - 24*f 5 = 0 := by
    linear_combination 15*h0 + 6*h10 + 8*h11 + h12 - 5*h13 - 2*h17 + 2*h18 -
      5*h2 + 5*h3 - h4 - 4*h5 - 4*h6 - h7 - 8*h8 + 4*h9
  have w : f 8 = 2*f 5 + 2*f 3 - f 2 := by linear_combination h0
  have w7 : f 7 = (f 2 * f 5 + f 4 - 2 * f 3)/2 := by linear_combination t7/2
  have w4 : f 4 = (-(f 2 * f 5) - f 2 + 4 * f 3 + 4 * f 5)/2 := by linear_combination t4/2
  have w5 : f 5 = (f 2 * f 3 - f 2 + 2 * f 3)/2 := by linear_combination t5/2
  simp only [w,w7,w4,w5] at A B
  have C : f 2 * (f 2 - 4) * (f 2 + 2) * (f 3 - 1) = 0 := by linear_combination 8*A
  have D : (5*f 2^2 - 2*f 2*f 3 + 16*f 2 - 8*f 3) * (f 3 - 1) = 0 := by
    linear_combination -2*B
  by_cases hb : f 3 = 1
  · exact Or.inl hb
  replace C := (mul_eq_zero.mp C).resolve_right (sub_ne_zero.mpr hb)
  replace D := (mul_eq_zero.mp D).resolve_right (sub_ne_zero.mpr hb)
  rcases mul_eq_zero.mp C with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h] at D
      exact Or.inr (Or.inl ⟨h, by linear_combination -D/8⟩)
    · have he := sub_eq_zero.mp h
      rw [he] at D
      exact Or.inr (Or.inr (Or.inl ⟨he, by linear_combination -D/16⟩))
  · have he : f 2 = -2 := by linear_combination h
    rw [he] at D
    exact Or.inr (Or.inr (Or.inr ⟨he, by linear_combination -D/4⟩))

end PrimeLaw.OddPairs
