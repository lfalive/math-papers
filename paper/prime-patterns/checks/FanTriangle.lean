import Mathlib
namespace PrimeFan
open scoped NumberTheorySymbols
variable {p q a b c d r s n : ℕ}


def Triangle (a b c : ℕ) (σ : ℤ) : Prop :=
  J(b | a) = σ ∧ J(a | b) = σ ∧ J(c | a) = σ ∧ J(a | c) = σ ∧
  J(c | b) = σ ∧ J(b | c) = σ

lemma flip (ha : a % 8 = 1) (hb : b % 8 = 1) : J(a | b) = J(b | a) :=
  jacobiSym.quadratic_reciprocity_one_mod_four (by omega) (Nat.odd_iff.mpr (by omega))

lemma two (ha : a % 8 = 1) : J(2 | a) = 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_mod_eight,ha]
  decide

lemma neg (ha : a % 8 = 1) (x : ℤ) : J(-x | a) = J(x | a) := by
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_one_mod_four (by omega),one_mul]

lemma shift (a b : ℕ) : J(b | a) = J((b:ℤ)-a | a) := by
  apply jacobiSym.mod_left'
  simp

/-- All six directions on a three-term progression reduce to one symbol at its root. -/
theorem triangle (ha : a % 8 = 1) (hb : b % 8 = 1) (hc : c % 8 = 1)
    (h : a+c=2*b) : Triangle a b c J((b:ℤ)-a | a) := by
  have h₁ := shift a b
  have h₂ : J(c | a) = J((b:ℤ)-a | a) := by
    rw [shift, show (c:ℤ)-a = 2*((b:ℤ)-a) by omega,
      jacobiSym.mul_left, two ha,one_mul]
  have h₃ : J(c | b) = J((b:ℤ)-a | a) := by
    rw [shift, show (c:ℤ)-b = -((a:ℤ)-b) by omega,neg hb,
      ← shift,flip ha hb,h₁]
  exact ⟨h₁,(flip ha hb).trans h₁,h₂,(flip ha hc).trans h₂,h₃,(flip hb hc).trans h₃⟩

theorem root (hp : p.Prime) (h : J(q | p) = 1) :
    ∃ x : ℕ,x^2 % p = q % p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  refine ⟨r.val,?_⟩
  have hr' : (q : ZMod p) = r*r := by simpa using hr
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow,ZMod.natCast_zmod_val,hr',sq]

#print axioms triangle
#print axioms root

end PrimeFan
