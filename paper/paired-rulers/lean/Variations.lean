import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace JointGrid
open Polynomial

def Mirror (p q : ℝ[X]) : Prop := ∀ i, q.coeff i = (-1:ℝ)^i * p.coeff i

lemma Mirror.sameDegree {p q : ℝ[X]} (h : Mirror p q) (hp : p ≠ 0) :
    q.natDegree = p.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · by_contra! lt
    have hq : q ≠ 0 := by intro e; simp [e] at lt
    have hn := leadingCoeff_ne_zero.mpr hq
    rw [←coeff_natDegree,h _,coeff_eq_zero_of_natDegree_lt lt,mul_zero] at hn
    contradiction
  · rw [h,coeff_natDegree]
    exact mul_ne_zero (by simp) (leadingCoeff_ne_zero.mpr hp)

lemma Mirror.drop {p q : ℝ[X]} (h : Mirror p q) (hp : p ≠ 0) :
    Mirror p.eraseLead q.eraseLead := by
  intro i
  by_cases he : i=p.natDegree
  · subst i
    rw [eraseLead_coeff_natDegree,mul_zero,←h.sameDegree hp,eraseLead_coeff_natDegree]
  · rw [eraseLead_coeff_of_ne (f:=q) i (by rw [h.sameDegree hp];exact he),
        eraseLead_coeff_of_ne (f:=p) i he,h]

lemma Mirror.leading {p q : ℝ[X]} (h : Mirror p q) (hp : p ≠ 0) :
    q.leadingCoeff = (-1:ℝ)^p.natDegree * p.leadingCoeff := by
  rw [←coeff_natDegree, h.sameDegree hp,h,coeff_natDegree]

lemma sign_pair {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcd : (c = a ∧ d = -b) ∨ (c = -a ∧ d = b)) :
    ¬(SignType.sign a = -SignType.sign b ∧ SignType.sign c = -SignType.sign d) := by
  have ha' : SignType.sign a ≠ 0 := by simp [ha]
  have hb' : SignType.sign b ≠ 0 := by simp [hb]
  rcases hcd with h|h <;> rw [h.1,h.2] <;> simp only [Left.sign_neg] <;>
    revert ha' hb' <;> cases SignType.sign a <;> cases SignType.sign b <;> decide

lemma step_bound {p q : ℝ[X]} (h : Mirror p q) (hp : p ≠ 0) (h1 : p.eraseLead ≠ 0)
    (hs : p.natDegree = p.eraseLead.natDegree + 1) :
    p.signVariations + q.signVariations ≤
      p.eraseLead.signVariations + q.eraseLead.signVariations + 1 := by
  have hq : q ≠ 0 := by
    intro e
    have := h.sameDegree hp
    simp [e,hs] at this
  have hcd : (q.leadingCoeff=p.leadingCoeff ∧ q.eraseLead.leadingCoeff= -p.eraseLead.leadingCoeff)
        ∨ (q.leadingCoeff= -p.leadingCoeff ∧ q.eraseLead.leadingCoeff=p.eraseLead.leadingCoeff) := by
    rw [h.leading hp,(h.drop hp).leading h1,hs,pow_succ]
    rcases Nat.even_or_odd p.eraseLead.natDegree with e|e
    · simp [e.neg_one_pow]
    · simp [e.neg_one_pow]
  have hne := sign_pair (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr h1) hcd
  rw [signVariations_eq_eraseLead_add_ite hp,signVariations_eq_eraseLead_add_ite hq]
  split_ifs with h2 h3 <;> first | exact False.elim (hne ⟨h2,h3⟩) | omega

theorem variation_bound (p q : ℝ[X]) (h : Mirror p q) (h0 : p.coeff 0 ≠ 0) :
    p.signVariations + q.signVariations ≤ p.natDegree ∧
    (p.natDegree ≤ p.signVariations + q.signVariations →
     ∀ i, i < p.natDegree → p.coeff i ≠ 0 ∨ p.coeff (i+1) ≠ 0) := by
  have hp : p ≠ 0 := by intro e; simp [e] at h0
  by_cases hn : p.natDegree = 0
  · have hq : q.natDegree = 0 := (h.sameDegree hp).trans hn
    have mono (f : ℝ[X]) (hf : f.natDegree = 0) : f.signVariations = 0 := by
      have h' := eq_C_of_natDegree_eq_zero hf
      rw [h',←monomial_zero_left,signVariations_monomial]
    simp [mono _ hn,mono _ hq, hn]
  have h0' : p.eraseLead.coeff 0 ≠ 0 := by rw [eraseLead_coeff_of_ne (f:=p) 0 (Ne.symm hn)];exact h0
  have h1 : p.eraseLead ≠ 0 := by intro e; simp [e] at h0'
  have lt := lt_natDegree_of_mem_eraseLead_support
    (mem_support_iff.mpr (show p.eraseLead.coeff p.eraseLead.natDegree ≠ 0 by
      rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr h1))
  obtain ⟨hu,ih⟩ := variation_bound _ _ (h.drop hp) h0'
  have hstep := p.signVariations_le_eraseLead_succ
  have hstep' := q.signVariations_le_eraseLead_succ
  have hb : p.signVariations + q.signVariations ≤
      p.eraseLead.signVariations+q.eraseLead.signVariations+(p.natDegree-p.eraseLead.natDegree) := by
    by_cases hc : p.natDegree = p.eraseLead.natDegree+1
    · have := step_bound h hp h1 hc
      omega
    · omega
  refine ⟨by omega,?_⟩
  intro hs i hi
  by_cases he : i+1 = p.natDegree
  · right
    rw [he,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  by_cases hle : i < p.eraseLead.natDegree
  · have hf := ih (by omega) i hle
    rwa [eraseLead_coeff_of_ne (f:=p) i (by omega),eraseLead_coeff_of_ne (f:=p) (i+1) (by omega)] at hf
  · have hv : i=p.eraseLead.natDegree := by omega
    left
    rw [←eraseLead_coeff_of_ne (f:=p) i (by omega),hv,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h1
termination_by p.natDegree
decreasing_by exact lt

#print axioms variation_bound
end JointGrid
