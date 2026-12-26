import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

abbrev Pol (ι : Type*) := MvPolynomial ι ℝ
abbrev Index (ι : Type*) := ι →₀ ℕ

/-- Coefficient reversal in the box from 0 to n. -/
inductive Mirror : Index ι → Pol ι → Pol ι → Prop
  | atom (a b : Index ι) (c : ℝ) :
      Mirror (a+b) (monomial a c) (monomial b c)
  | plus {n : Index ι} {p q f g : Pol ι} :
      Mirror n p q → Mirror n f g → Mirror n (p+f) (q+g)

variable {n m : Index ι} {p q f g : Pol ι}

lemma Mirror.unit : Mirror (0 : Index ι) 1 1 := by
  simpa using Mirror.atom (0 : Index ι) 0 1

theorem Mirror.mul (h : Mirror n p q) (k : Mirror m f g) :
    Mirror (n+m) (p*f) (q*g) := by
  induction h with
  | atom a b c =>
    induction k with
    | atom u v d =>
      rw [monomial_mul_monomial,monomial_mul_monomial,add_add_add_comm]
      exact .atom _ _ _
    | plus _ _ ih ig =>
      rw [mul_add,mul_add]
      exact .plus ih ig
  | plus _ _ ih ig =>
    rw [add_mul,add_mul]
    exact .plus ih ig

lemma Mirror.equal (h : Mirror n p q) {a b : Index ι} (he : a+b=n) : p.coeff a=q.coeff b := by
  induction h with
  | atom u v c =>
    have h : u=a ↔ v=b := by
      constructor
      · rintro rfl
        exact (add_left_cancel he).symm
      rintro rfl
      exact (add_right_cancel he).symm
    simp only [coeff_monomial,h]
  | plus _ _ ih ig =>
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih he,ig he]

lemma Mirror.complete (h : Mirror n p q) {a : Index ι} (ha : p.coeff a ≠ 0) :
    ∃ b, a+b=n := by
  induction h with
  | atom u v c =>
    have he : u=a := by
      by_contra hne
      simp [coeff_monomial,hne] at ha
    exact ⟨v,he ▸ rfl⟩
  | @plus n p q t u _ _ ih ig =>
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at ha
    by_cases he : p.coeff a=0
    · apply ig
      simpa [he] using ha
    exact ih he

theorem Mirror.central (h : Mirror n p q) (hp : p ≠ 0) : 0 < (p*q).coeff n := by
  obtain ⟨a,ha⟩ : ∃ a, p.coeff a ≠ 0 := by
    by_contra! hf
    exact hp (by ext i;rw [hf];rfl)
  obtain ⟨b,hb⟩ := h.complete ha
  rw [coeff_mul]
  apply sum_pos'
  · intro t ht
    rw [←h.equal (mem_antidiagonal.mp ht)]
    exact mul_self_nonneg _
  refine ⟨(a,b),mem_antidiagonal.mpr hb,?_⟩
  change 0 < p.coeff a * q.coeff b
  rw [←h.equal hb]
  exact mul_self_pos.mpr ha

#print axioms Mirror.mul
#print axioms Mirror.central
end
end JointGrid.Multi
