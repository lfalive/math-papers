import ResidueMass
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Finset
namespace Pencils
open scoped Classical

theorem harmonic_charge (Q : ℕ) :
    (↑(∑ d ∈ U Q, (Q/d)^2*d):ℝ) ≤ (Q:ℝ)^2*(1+Real.log Q) := by
  have hh := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at hh
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have hs : U Q = Icc 1 Q := by ext;rw [mem,mem_Icc];omega
  rw [Nat.cast_sum,← hs,mul_sum]
  apply sum_le_sum
  intro d hd
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (mem.mp hd).1
  rw [← div_eq_mul_inv, le_div_iff₀ hp,Nat.cast_mul,Nat.cast_pow]
  have hf : (↑(Q/d):ℝ)*d ≤ Q := by exact_mod_cast Nat.div_mul_le_self Q d
  rw [mul_assoc,← sq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hf 2

noncomputable def exceptional (E : Finset ℕ) (Q : ℕ) (T : ℝ) :=
  (U Q).filter fun (q : ℕ) => ∃ r : ℕ, r < q ∧ T ≤ (q:ℝ)*((E.filter fun (x : ℕ) => x%q = r).card:ℝ)

theorem arbitrary {E : Finset ℕ} {H : ℕ} (h : E ⊆ U H) (Q : ℕ) (T : ℝ) (ht : 0 ≤ T) :
    (((exceptional E Q T).card:ℝ)*T)^2 ≤
      E.card*(H*((Q:ℝ)^2*(1+Real.log Q)) + (Q:ℝ)^4) := by
  have he : ∀ q : ℕ, ∃ r : ℕ, q ∈ exceptional E Q T →
      T ≤ (q:ℝ)*((E.filter fun (x : ℕ) => x%q = r).card:ℝ) := by
    intro q
    by_cases hq : q ∈ exceptional E Q T
    · obtain ⟨r,_,hr⟩ := (mem_filter.mp hq).2
      exact ⟨r,fun _ => hr⟩
    exact ⟨0,fun hf => False.elim (hq hf)⟩
  choose a ha using he
  have h₁ : (exceptional E Q T).card*T ≤ (↑(∑ q ∈ U Q, q*hits E a q):ℝ) := by
    rw [← nsmul_eq_mul,← sum_const,Nat.cast_sum]
    apply le_trans (b:=∑ q ∈ exceptional E Q T, (↑(q*hits E a q):ℝ))
    · exact sum_le_sum fun q hq => by rw [Nat.cast_mul];exact ha q hq
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun q _ _ => Nat.cast_nonneg _
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr (exception h a Q)
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at h₂
  apply le_trans (pow_le_pow_left₀ (by positivity) h₁ 2)
  apply le_trans h₂
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (harmonic_charge Q) (by positivity)) _) (by positivity)

#print axioms harmonic_charge
#print axioms arbitrary
end Pencils
