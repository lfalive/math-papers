import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace Pencils
open Finset

def U (Q : ℕ) := Ioc 0 Q
lemma mem {x Q : ℕ} : x ∈ U Q ↔ 0 < x ∧ x ≤ Q := mem_Ioc
@[simp] lemma size (Q : ℕ) : (U Q).card = Q := by simp [U]

theorem pair (Q q r : ℕ) (hq : q ∈ U Q) (hr : r ∈ U Q) :
    q.gcd r ≤ ∑ d ∈ U Q, if d ∣ q ∧ d ∣ r then d else 0 := by
  have hp : q.gcd r ∈ U Q :=
    mem.mpr ⟨Nat.gcd_pos_of_pos_left _ (mem.mp hq).1,
      (Nat.le_of_dvd (mem.mp hr).1 (Nat.gcd_dvd_right ..)).trans (mem.mp hr).2⟩
  apply le_trans _ (single_le_sum (f:=fun d => if d ∣ q ∧ d ∣ r then d else 0)
    (fun _ _ => Nat.zero_le _) hp)
  simp [Nat.gcd_dvd_left,Nat.gcd_dvd_right]

theorem count (d Q : ℕ) : (∑ q ∈ U Q, ∑ r ∈ U Q,
    if d ∣ q ∧ d ∣ r then d else 0) = (Q/d)^2 * d := by
  have hn (q : ℕ) : (∑ r ∈ U Q, if d ∣ q ∧ d ∣ r then d else 0) =
      if d ∣ q then (Q/d)*d else 0 := by
    by_cases hp : d ∣ q
    · simp only [hp,true_and,ite_true,← sum_filter,U,sum_const,smul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    simp [hp]
  simp_rw [hn]
  simp only [← sum_filter,U,sum_const,smul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div,pow_two,mul_assoc]

theorem gcds (Q : ℕ) :
    (∑ q ∈ U Q, ∑ r ∈ U Q, q.gcd r) ≤ ∑ d ∈ U Q, (Q/d)^2*d := by
  apply le_trans (b := ∑ q ∈ U Q, ∑ r ∈ U Q, ∑ d ∈ U Q, if d ∣ q ∧ d ∣ r then d else 0)
  · exact sum_le_sum fun q hq => sum_le_sum fun r hr => pair Q q r hq hr
  simp_rw [sum_comm (s:=U Q) (t:=U Q) (f:=fun r d => if d ∣ _ ∧ d ∣ r then d else 0)]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun d _ => count d Q)

#print axioms count
#print axioms gcds
end Pencils
