import ProfileGrid

namespace BuchstabGrid

theorem roundUp (k j : ℕ) (h : 0 < j) : k ≤ ((k+j-1)/j)*j := by
  have ha := Nat.mod_add_div (k+j-1) j
  have hb := Nat.mod_lt (k+j-1) h
  rw [Nat.mul_comm]
  omega

theorem rounding (X : ℕ → ℝ) (h : ∀ i ≤ width, X (width+i) = scale)
    (step : ∀ j, width ≤ j → j < 6*width →
      X j / ((j:ℝ)+1) ≤ X (width+j+1) - X (width+j) ∧
      X (width+j+1) - X (width+j) ≤ X (j+1) / j) : Enclosure X := by
  constructor
  · intro i hi
    simp [Contains,h i hi,unit]
  intro i hi hu b x y hb hx hy
  have hp : 0 < i := lt_of_lt_of_le (by decide : 0 < width) hi
  obtain ⟨hl,hr⟩ := step i hi hu
  have hf : (↑(x.lo/(i+1)):ℝ) ≤ X i / ((i:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ hx.1
    exact_mod_cast Nat.div_mul_le_self x.lo (i+1)
  have hc : X (i+1) / (i:ℝ) ≤ (↑((y.hi+i-1)/i):ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_trans hy.2
    exact_mod_cast roundUp y.hi i hp
  simp only [Contains,advance,Nat.cast_add]
  constructor
  · linarith only [hf,hl,hb.1]
  linarith only [hc,hr,hb.2]

#print axioms rounding
end BuchstabGrid
