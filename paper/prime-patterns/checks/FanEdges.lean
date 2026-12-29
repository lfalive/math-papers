import FanMultiplier
namespace PrimeFan
open scoped NumberTheorySymbols
variable {p q a b c d r s n : ℕ}


def One (x : ℕ) := x.Prime ∧ x % 8 = 1

def Marked (n : ℕ) (A : Set ℕ) (x : ℕ) : Prop :=
  x ∈ A ∧ 2*x < n ∧ One x ∧ One (n-x)

def Triple (n : ℕ) (A : Set ℕ) (p t : ℕ) (σ τ : ℤ) : Prop :=
  0 < t ∧ Marked n A p ∧ Marked n A (p+t) ∧ Marked n A (p+2*t) ∧
  Triangle p (p+t) (p+2*t) σ ∧ Triangle (n-p) (n-(p+t)) (n-(p+2*t)) τ

lemma Match {A : Set ℕ} (h₀ : Marked n A p) (h₁ : Marked n A (p+d)) (h₂ : Marked n A (p+2*d))
    (hd : 0 < d) : Triple n A p d J(d | p) J(d | n-p) := by
  refine ⟨hd,h₀,h₁,h₂,?_,?_⟩
  · have h := triangle h₀.2.2.1.2 h₁.2.2.1.2 h₂.2.2.1.2 (by omega)
    rwa [show ((p+d:ℕ):ℤ)-p = d by omega] at h
  have hlt := h₂.2.1
  have h := triangle h₀.2.2.2.2 h₁.2.2.2.2 h₂.2.2.2.2 (by omega)
  rwa [show ((n-(p+d):ℕ):ℤ)-((n-p:ℕ):ℤ) = -(d:ℤ) by omega,neg h₀.2.2.2.2] at h

theorem four {A : Set ℕ}
    (hd : 0 < d) (hdp : d < p)
    (hr : Odd r) (hrs : 1 < r) (hrd : r ∣ d) (hs : Odd s) (hss : 1 < s) (hsd : s ∣ d)
    (hb : Basis J(p | r) J(((n-p : ℕ) : ℤ) | r) J(p | s) J(((n-p : ℕ) : ℤ) | s))
    (h₀ : Marked n A p)
    (ht : ∀ e, Allowed r s e → Marked n A (p+e*d) ∧ Marked n A (p+2*(e*d)))
    (σ τ : ℤ) (hx : Sign σ) (hy : Sign τ) :
    ∃ e, Allowed r s e ∧ Triple n A p (e*d) σ τ := by
  have a := h₀.2.2.1.1
  have b := h₀.2.2.2.1
  have hp := h₀.2.2.1.2
  have hq := h₀.2.2.2.2
  have hv := h₀.2.1
  have l₁ : r ≤ d := Nat.le_of_dvd hd hrd
  have l₂ : s ≤ d := Nat.le_of_dvd hd hsd
  have hrp : p % 4 = 1 := by omega
  have hrq : (n-p) % 4 = 1 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hrp hr,
    jacobiSym.quadratic_reciprocity_one_mod_four hrq hr,
    jacobiSym.quadratic_reciprocity_one_mod_four hrp hs,
    jacobiSym.quadratic_reciprocity_one_mod_four hrq hs] at hb
  obtain ⟨e,he,hx',hy'⟩ := select
    (sign_of_lt a (d:=r) (by omega) (by omega))
    (sign_of_lt b (d:=r) (by omega) (by omega))
    (sign_of_lt a (d:=s) (by omega) (by omega))
    (sign_of_lt b (d:=s) (by omega) (by omega)) hb
    (sign_of_lt a hd hdp) (sign_of_lt b hd (by omega)) hx hy
  have he' : 0 < e := by
    rcases he with rfl|rfl|rfl|rfl <;> positivity
  have h := Match h₀ (ht e he).1 (ht e he).2 (Nat.mul_pos he' hd)
  rw [Nat.cast_mul,hx',hy'] at h
  exact ⟨e,he,h⟩

#print axioms Match
#print axioms four

end PrimeFan
