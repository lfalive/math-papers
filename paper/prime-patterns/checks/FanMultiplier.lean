import FanTriangle
namespace PrimeFan
open scoped NumberTheorySymbols
variable {p q a b c d r s n : ℕ}


def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

lemma sign_of_lt (hp : p.Prime) (hd : 0 < d) (hd' : d < p) : Sign J(d | p) := by
  have hc : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr (fun h => hd'.not_ge (Nat.le_of_dvd hd h))
  apply jacobiSym.eq_one_or_neg_one
  simpa [Int.gcd] using hc.symm.gcd_eq_one

instance (x : ℤ) : Decidable (Sign x) := by unfold Sign;infer_instance

private def bit (x : Bool) : ℤ := if x then -1 else 1

private lemma byBit {x : ℤ} (h : Sign x) : ∃ i : Bool, x = bit i :=
  h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)

def Basis (a b c d : ℤ) : Prop := (a,b) ≠ (1,1) ∧ (c,d) ≠ (1,1) ∧ (a,b) ≠ (c,d)
instance (a b c d : ℤ) : Decidable (Basis a b c d) := by unfold Basis;infer_instance

lemma basis_cases {a b c d x y : ℤ}
    (ha : Sign a) (hb : Sign b) (hc : Sign c) (hd : Sign d)
    (hx : Sign x) (hy : Sign y) (h : Basis a b c d) :
    (x,y)=(1,1) ∨ (x,y)=(a,b) ∨ (x,y)=(c,d) ∨ (x,y)=(a*c,b*d) := by
  obtain ⟨i,rfl⟩ := byBit ha
  obtain ⟨j,rfl⟩ := byBit hb
  obtain ⟨k,rfl⟩ := byBit hc
  obtain ⟨l,rfl⟩ := byBit hd
  obtain ⟨m,rfl⟩ := byBit hx
  obtain ⟨n,rfl⟩ := byBit hy
  clear ha hb hc hd hx hy
  revert i j k l m n
  decide

lemma Sign.mul {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

lemma Sign.cancel {x : ℤ} (hx : Sign x) (y : ℤ) : y*x*x = y := by
  rcases hx with rfl|rfl <;> ring

def Allowed (r s e : ℕ) : Prop := e=1 ∨ e=r ∨ e=s ∨ e=r*s

theorem select {σ τ : ℤ}
    (h₁ : Sign J(r | p)) (h₂ : Sign J(r | q)) (h₃ : Sign J(s | p)) (h₄ : Sign J(s | q))
    (hb : Basis J(r | p) J(r | q) J(s | p) J(s | q))
    (hd : Sign J(d | p)) (hd' : Sign J(d | q)) (hx : Sign σ) (hy : Sign τ) :
    ∃ e : ℕ, Allowed r s e ∧ J((e:ℤ)*d | p) = σ ∧ J((e:ℤ)*d | q) = τ := by
  obtain ⟨e,he,hv⟩ : ∃ e : ℕ, Allowed r s e ∧
      (σ*J(d | p),τ*J(d | q)) = (J(e | p),J(e | q)) := by
    rcases basis_cases h₁ h₂ h₃ h₄ (hx.mul hd) (hy.mul hd') hb with h|h|h|h
    · exact ⟨1,.inl rfl,by simpa [jacobiSym.one_left] using h⟩
    · exact ⟨r,.inr (.inl rfl),h⟩
    · exact ⟨s,.inr (.inr (.inl rfl)),h⟩
    · exact ⟨r*s,.inr (.inr (.inr rfl)),by simpa [jacobiSym.mul_left] using h⟩
  refine ⟨e,he,?_⟩
  rw [Prod.mk.injEq] at hv
  rw [jacobiSym.mul_left,jacobiSym.mul_left,← hv.1,← hv.2,hd.cancel,hd'.cancel]
  trivial

#print axioms sign_of_lt
#print axioms basis_cases
#print axioms select

end PrimeFan
