import OFirst

namespace PrimeLaw.OddPairs

/-- Odd primes and all endpoints divisible by four carry zero values. -/
def Degenerate (f : ℕ → ℂ) : Prop :=
  f 2 = 0 ∧ (∀ p : ℕ, p.Prime → 2 < p → f p = 0) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → 2 < q → q < p →
      (4 ∣ p+q → f (p+q) = 0) ∧ (4 ∣ p-q → f (p-q) = 0)

variable {f : ℕ → ℂ}

theorem vanish_at_odd_primes (F : Law f) (h2 : f 2 = 0) (h3 : f 3 = 0) :
    ∀ p : ℕ, p.Prime → 2 < p → f p = 0 := by
  obtain ⟨h5,h4,h7,_⟩ := initial F
  rw [h2,h3] at h5 h4 h7
  have e5 : f 5 = 0 := by linear_combination h5/2
  rw [e5] at h4 h7
  have e4 : f 4 = 0 := by linear_combination h4/2
  rw [e4] at h7
  have e7 : f 7 = 0 := by linear_combination h7/2
  have h8 := F.pair 5 3 (by decide) (by decide) (by decide) (by decide)
  change f 8 + f 2 = _ at h8
  rw [h2,h3,e5] at h8
  have e8 : f 8 = 0 := by linear_combination h8
  have h17 := F.pair 17 3 (by decide) (by decide) (by decide) (by decide)
  change f 20 + f 14 = _ at h17
  rw [F.mult 4 5 (by decide),F.mult 2 7 (by decide),e4,h2,h3] at h17
  have e17 : f 17 = 0 := by linear_combination -h17/2
  have small (p : ℕ) (hp : p.Prime) (ho : 2 < p) (h : p ≤ 17) : f p = 0 := by
    have h11 := F.pair 11 3 (by decide) (by decide) (by decide) (by decide)
    change f 14 + f 8 = _ at h11
    rw [F.mult 2 7 (by decide),h2,e8,h3] at h11
    have e11 : f 11 = 0 := by linear_combination -h11/2
    have h13 := F.pair 13 5 (by decide) (by decide) (by decide) (by decide)
    change f 18 + f 8 = _ at h13
    rw [F.mult 2 9 (by decide),h2,e8,e5] at h13
    have e13 : f 13 = 0 := by linear_combination -h13/2
    interval_cases p <;> first | assumption | norm_num at hp
  intro p hp ho
  by_cases h : p ≤ 17
  · exact small p hp ho h
  have hp' := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨r,hr,hr',hm⟩ := anchor false hp'
  simp only [Bool.false_eq_true,↓reduceIte] at hm
  have ht := hr.two_le
  have H := F.pair p r hp hr (by omega) (by omega)
  have hs : f (p+r) = 0 := by
    rw [show p+r = 4*((p+r)/4) by omega,F.mult 4 _ (four_coprime _ (by omega)),e4,zero_mul]
  rw [hs,vanishing F h2 (show (p-r)%4 = 2 by omega),small r hr (by omega) hr'] at H
  linear_combination -H/2

theorem degenerate (F : Law f) (h2 : f 2 = 0) (h3 : f 3 = 0) : Degenerate f := by
  have h := vanish_at_odd_primes F h2 h3
  refine ⟨h2,h,?_⟩
  intro p q hp hq ho ht
  have H := F.pair p q hp hq ho ht
  rw [h p hp (by omega), h q hq ho] at H
  have hu := hq.eq_two_or_odd.resolve_left (by omega)
  constructor
  · intro he
    rw [vanishing F h2 (show (p-q)%4 = 2 by omega)] at H
    linear_combination H
  · intro he
    rw [vanishing F h2 (show (p+q)%4 = 2 by omega)] at H
    linear_combination H

theorem Degenerate.pair (H : Degenerate f)
    (hm : ∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ho : 2 < q) (ht : q < p) :
    f (p+q) + f (p-q) = 2*f p + 2*f q := by
  obtain ⟨h2,h,h₄⟩ := H
  have hv (x : ℕ) (hx : x%4=2) : f x = 0 := by
    rw [show x = 2*(x/2) by omega, hm 2 _ (two_coprime _ (by omega)),h2,zero_mul]
  have hh := hp.eq_two_or_odd.resolve_left (by omega)
  have hu := hq.eq_two_or_odd.resolve_left (by omega)
  rw [h p hp (by omega), h q hq ho]
  by_cases he : 4 ∣ p+q
  · rw [(h₄ p q hp hq ho ht).1 he,hv (p-q) (by omega)]
    ring
  · rw [(h₄ p q hp hq ho ht).2 (by omega),hv (p+q) (by omega)]
    ring

end PrimeLaw.OddPairs
