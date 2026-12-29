import FanTriangle
namespace PrimeFan
open scoped NumberTheorySymbols
variable {p q a b c d r s n : ℕ}

open ZMod

/-- Entries use the earlier term as denominator first. -/
def Profile (a b c : ℕ) (ε κ σ : ℤ) : Prop :=
  J(b | a) = σ ∧ J(c | b) = σ ∧ J(c | a) = κ*σ ∧
  J(a | b) = ε*σ ∧ J(b | c) = ε*σ ∧ J(a | c) = ε*(κ*σ)

lemma reflect (ha : a%2=1) (hb : a%4=b%4) :
    J(a | b) = χ₄ a * J(b | a) := by
  by_cases hx : a%4=1
  · rw [χ₄_nat_one_mod_four hx,one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four hx (Nat.odd_iff.mpr (by omega))
  have h : a%4=3 := by omega
  rw [χ₄_nat_three_mod_four h,neg_one_mul]
  exact jacobiSym.quadratic_reciprocity_three_mod_four h (by omega)

lemma follow (ha : a%2=1) (hb : a%4=b%4) (hc : a+c=2*b) :
    J(c | b) = J(b | a) := by
  have h : Odd b := Nat.odd_iff.mpr (by omega)
  have hχ : χ₄ b * χ₄ a = 1 := by
    rw [χ₄_nat_eq_if_mod_four,χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num <;> omega
  rw [shift, show (c:ℤ)-b = -((a:ℤ)-b) by omega,
    jacobiSym.neg _ h, ← shift,reflect ha hb,← mul_assoc,hχ,one_mul]

/-- Neither primality, coprimality, nor the order of the terms is needed. -/
theorem odd_profile (ha : a%2=1) (hb : a%4=b%4) (hc : a+c=2*b) :
    Profile a b c (χ₄ a) (χ₈ a) J((b:ℤ)-a | a) := by
  have h₁ := shift a b
  have h₂ := (follow ha hb hc).trans h₁
  have h₃ : J(c | a) = χ₈ a * J((b:ℤ)-a | a) := by
    rw [shift,show (c:ℤ)-a = 2*((b:ℤ)-a) by omega,
      jacobiSym.mul_left,jacobiSym.at_two (Nat.odd_iff.mpr ha)]
  have hχ : χ₄ b = χ₄ a := by
    rw [χ₄_nat_eq_if_mod_four,χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  refine ⟨h₁,h₂,h₃,?_,?_,?_⟩
  · rw [reflect ha hb,h₁]
  · rw [reflect (a:=b) (b:=c) (by omega) (by omega),h₂,hχ]
  · rw [reflect (a:=a) (b:=c) ha (by omega),h₃]

theorem odd_backwards {ε κ σ : ℤ} (hp : Profile a b c ε κ σ) (he : ε*ε=1) :
    Profile c b a ε κ (ε*σ) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp
  refine ⟨h₅,h₄,?_,?_,?_,?_⟩
  · rw [h₆];ring
  · rw [h₂,← mul_assoc,he,one_mul]
  · rw [h₁,← mul_assoc,he,one_mul]
  · rw [h₃];linear_combination -(κ*σ)*he

#print axioms reflect
#print axioms follow
#print axioms odd_profile
#print axioms odd_backwards

end PrimeFan
