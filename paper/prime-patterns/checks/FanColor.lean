import FanEdges
namespace PrimeFan
open scoped NumberTheorySymbols
variable {p q a b c d r s n : ℕ}


def Lit (n : ℕ) (A : Set ℕ) (p : ℕ) := p ∈ A ∧ 2*p < n ∧ One p ∧ (n-p).Prime

theorem pick {A : Set ℕ} (hd : 0 < d) (hdp : d < p)
    (hr : Odd r) (hrp : 1 < r) (hr₀ : J(p | r) = -1)
    (h₀ : Lit n A p)
    (ht : ∀ e : ℕ, e=1 ∨ e=r → Lit n A (p+e*d) ∧ Lit n A (p+2*(e*d)))
    (σ : ℤ) (hx : Sign σ) :
    ∃ e : ℕ, (e=1 ∨ e=r) ∧ 0 < e*d ∧ Lit n A (p+e*d) ∧ Lit n A (p+2*(e*d)) ∧
      Triangle p (p+e*d) (p+2*(e*d)) σ := by
  have hp := h₀.2.2.1.2
  have hd' := sign_of_lt h₀.2.2.1.1 hd hdp
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p % 4 = 1) hr] at hr₀
  have h : ∃ e : ℕ, (e = 1 ∨ e = r) ∧ J(((e*d:ℕ):ℤ) | p) = σ := by
    by_cases h : J(d | p) = σ
    · exact ⟨1,.inl rfl,by simpa using h⟩
    refine ⟨r,.inr rfl,?_⟩
    rw [Nat.cast_mul,jacobiSym.mul_left,hr₀]
    unfold Sign at hx hd'
    omega
  obtain ⟨e,he,hs⟩ := h
  have he' : 0 < e := by omega
  obtain ⟨u,v⟩ := ht e he
  refine ⟨e,he,Nat.mul_pos he' hd,u,v,?_⟩
  have h := triangle hp u.2.2.1.2 v.2.2.1.2 (by omega)
  rwa [show ((p+e*d:ℕ):ℤ)-p = ((e*d:ℕ):ℤ) by omega,hs] at h

theorem positive {A : Set ℕ} (hd : 0 < d) (hdp : d < p)
    (hr : Odd r) (hrp : 1 < r) (hr₀ : J(p | r) = -1)
    (h₀ : Lit n A p)
    (ht : ∀ e : ℕ, e=1 ∨ e=r → Lit n A (p+e*d) ∧ Lit n A (p+2*(e*d))) :
    ∃ x y z : ℕ, Lit n A x ∧ Lit n A y ∧ Lit n A z ∧ x < y ∧ y < z ∧ x+z=2*y ∧
      (∃ t : ℕ,t^2 % x = y % x) ∧
      (∃ t : ℕ,t^2 % x = z % x) ∧ (∃ t : ℕ,t^2 % y = z % y) := by
  obtain ⟨e',_,h',u',v',a',_,b',_,c',_⟩ := pick hd hdp hr hrp hr₀ h₀ ht 1 (.inl rfl)
  exact ⟨p,p+e'*d,p+2*(e'*d),h₀,u',v',by omega,by omega,by omega,
    root h₀.2.2.1.1 a',root h₀.2.2.1.1 b',root u'.2.2.1.1 c'⟩

/-- The prime table is supplied as a hypothesis. The colors can be arbitrary. -/
theorem from_table {C : Type} (color : ℕ → C) (hd : 0 < d) (hdp : d < p)
    (hr : Odd r) (hrp : 1 < r) (hr₀ : J(p | r) = -1)
    (hall : ∀ i ≤ 2*r, let x := p+i*d
            color x = color p ∧ 2*x < n ∧ One x ∧ (n-x).Prime) :
    ∃ x y z : ℕ, Lit n {v | color v = color p} x ∧ Lit n {v | color v = color p} y ∧
      Lit n {v | color v = color p} z ∧ x < y ∧ y < z ∧ x+z=2*y ∧
      (∃ t : ℕ,t^2 % x = y % x) ∧
      (∃ t : ℕ,t^2 % x = z % x) ∧ (∃ t : ℕ,t^2 % y = z % y) := by
  have H (i) (hi : i ≤ 2*r) : Lit n {v | color v = color p} (p+i*d) := hall i hi
  apply positive hd hdp hr hrp hr₀ (by simpa using H 0 (by omega))
  intro e he
  exact ⟨H e (by omega), by rw [← mul_assoc];exact H _ (by omega)⟩

#print axioms pick
#print axioms positive
#print axioms from_table

end PrimeFan
