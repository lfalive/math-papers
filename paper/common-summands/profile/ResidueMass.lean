import ResiduePair
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Pencils
open Finset

def w (a : ℕ → ℕ) (Q h : ℕ) := ∑ q ∈ U Q, if congr a q h then q else 0
def hits (E : Finset ℕ) (a : ℕ → ℕ) (q : ℕ) := (E.filter (congr a q)).card

theorem swap (E : Finset ℕ) (a : ℕ → ℕ) (Q : ℕ) :
    ∑ h ∈ E, w a Q h = ∑ q ∈ U Q, q*hits E a q := by
  unfold w hits
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]

theorem mixed (a : ℕ → ℕ) (H q r : ℕ) :
    ∑ h ∈ U H, (if congr a q h then q else 0)*(if congr a r h then r else 0) =
    q*r*(meet a H q r).card := by
  have aux (h : ℕ) : (if congr a q h then q else 0)*(if congr a r h then r else 0) =
      if congr a q h ∧ congr a r h then q*r else 0 := by
    by_cases hq : congr a q h <;> by_cases hr : congr a r h <;> simp [hq,hr]
  simp_rw [aux]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rfl

theorem energy (a : ℕ → ℕ) (Q H : ℕ) :
    ∑ h ∈ U H, (w a Q h)^2 ≤ H*(∑ d ∈ U Q, (Q/d)^2*d) + Q^4 := by
  calc
    _ = ∑ q ∈ U Q, ∑ r ∈ U Q, q*r*(meet a H q r).card := by
      simp only [w,pow_two,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => by rw [sum_comm];exact sum_congr rfl fun r _ => mixed a H q r
    _ ≤ ∑ q ∈ U Q, ∑ r ∈ U Q, (H*q.gcd r + Q*Q) := by
      exact sum_le_sum fun q hq => sum_le_sum fun r hr =>
        (charge ..).trans (Nat.add_le_add_left (Nat.mul_le_mul (mem.mp hq).2 (mem.mp hr).2) _)
    _ ≤ _ := by
      simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size]
      rw [show Q*(Q*(Q*Q)) = Q^4 by ring]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (gcds Q)) _

theorem exception {E : Finset ℕ} {H : ℕ} (h : E ⊆ U H) (a : ℕ → ℕ) (Q : ℕ) :
    (∑ q ∈ U Q, q*hits E a q)^2 ≤ E.card*(H*(∑ d ∈ U Q, (Q/d)^2*d) + Q^4) := by
  have he := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℕ)) (w a Q)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at he
  rw [← swap]
  apply he.trans
  apply Nat.mul_le_mul_left
  exact (sum_le_sum_of_subset h).trans (energy a Q H)

#print axioms energy
#print axioms exception
end Pencils
