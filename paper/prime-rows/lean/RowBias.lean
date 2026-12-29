import RowPrimitive
import RowDual

namespace PrimeRows
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem prime_prod (s : Finset ℕ) (h : ∀ q ∈ s, Nat.Prime q) :
    (∑ q ∈ s, q) ≤ ∏ q ∈ s, q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q t hq ih =>
    have ht : ∀ p ∈ t, Nat.Prime p := fun p hp => h p (mem_insert_of_mem hp)
    have hu := ih ht
    have hx := (h q (mem_insert_self ..)).two_le
    rw [sum_insert hq,prod_insert hq]
    rcases eq_empty_or_nonempty t with he|⟨p,hp⟩
    · simp [he]
    have hh : 2 ≤ ∑ p ∈ t, p := (ht p hp).two_le.trans
      (single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) hp)
    nlinarith [Nat.mul_le_mul_left q hu]

theorem prime_budget (Q : Finset ℕ) (prime : ∀ q ∈ Q, Nat.Prime q) {m : ℕ} (hm : 0 < m) :
    (∑ q ∈ Q with q ∣ m, q) ≤ m := by
  have hs : Q.filter (· ∣ m) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨prime _ ha,hb,hm.ne'⟩
  refine le_trans (sum_le_sum_of_subset hs) ?_
  exact (prime_prod _ fun p hp => (Nat.mem_primeFactors.mp hp).1).trans
    (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))

noncomputable def signal (Q : Finset ℕ) (w : ℕ → ℝ) (z : ℂ) :=
  ∑ q ∈ Q, (w q:ℂ) * z^q

theorem divisor_error (Q : Finset ℕ) (w : ℕ → ℝ) (s : ℝ)
    (prime : ∀ q ∈ Q, Nat.Prime q) (hs : 0 ≤ s)
    (hw : ∀ q ∈ Q, 0 ≤ w q ∧ w q ≤ s) {m : ℕ} (hm : 0 < m) :
    ‖(∑ z ∈ primitiveRoots m ℂ, signal Q w z) -
      (∑ q ∈ Q, (w q:ℂ))*(μ m:ℂ)‖ ≤ s*m := by
  unfold signal
  rw [sum_comm,sum_mul,← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ q ∈ Q, if q ∣ m then s*(q:ℝ) else 0 := by
      refine sum_le_sum fun q hq => ?_
      rw [← mul_sum,← mul_sub]
      change ‖(w q:ℂ)*(coeff m q-(μ m:ℂ))‖ ≤ _
      rw [prime_coeff hm (prime q hq),add_sub_cancel_left]
      by_cases hd : q ∣ m
      · simp only [ite_eq_left hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (hw q hq).1,Complex.norm_natCast]
        have hn : ‖(μ (m/q):ℂ)‖ ≤ 1 := by
          rcases moebius_eq_or (m/q) with h|h|h <;> simp [h]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (hw q hq).1 hn).trans
          (hw q hq).2) (by positivity)
      simp [hd]
    _ ≤ _ := by
      rw [← sum_filter,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hs
      rw [← Nat.cast_sum]
      exact_mod_cast prime_budget Q prime hm

theorem block_major (Q : Finset ℕ) (w : ℕ → ℝ) (s : ℝ)
    (prime : ∀ q ∈ Q, Nat.Prime q) (hs : 0 ≤ s)
    (hw : ∀ q ∈ Q, 0 ≤ w q ∧ w q ≤ s) {m : ℕ} (hm : 0 < m)
    (sq : Squarefree m) (ht : 2*s*m ≤ ∑ q ∈ Q, w q) :
    (∑ q ∈ Q, w q) ≤ 2*‖∑ z ∈ primitiveRoots m ℂ, signal Q w z‖ := by
  have he := divisor_error Q w s prime hs hw hm
  rw [← norm_neg,neg_sub] at he
  have hj := le_trans (norm_sub_norm_le _ _) he
  have hb : ‖(μ m:ℂ)‖ = 1 := by
    rcases moebius_eq_or m with h|h|h
    · exact False.elim (moebius_ne_zero_iff_squarefree.mpr sq h)
    · simp [h]
    simp [h]
  rw [norm_mul,hb,mul_one,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun q hq => (hw q hq).1))] at hj
  linarith

#print axioms divisor_error
#print axioms block_major
end PrimeRows
