import DigitSelect
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
namespace DigitWindow
open Finset

variable {b R k u P : ℕ} {w : List ℕ} {s : ℕ → ℕ}

theorem mass_sum (a : List ℕ) (f : ℕ → ℕ) :
    mass a f = ∑ i, f (a.get i) := by
  rw [← Fin.sum_ofFn]
  change mass a f = (List.ofFn (f ∘ a.get)).sum
  rw [← List.map_ofFn]
  simp [mass]

def active (u i j : ℕ) : ℕ := if i ≤ j ∧ j < i+u then 1 else 0

theorem active_sum (i j u : ℕ) :
    active u i j = ∑ x ∈ range u, if x+i=j then 1 else 0 := by
  by_cases hi : i ≤ j
  · have hx (x : ℕ) : x+i=j ↔ x=j-i := by omega
    simp only [active,hx,sum_ite_eq',mem_range]
    split <;> split <;> omega
  have hx (x : ℕ) : x+i≠j := by omega
  simp [active,hx,hi]

theorem cover (h : Windows s w b R k u) (hp : P*u ≤ R) (hr : 0<R) (j : ℕ) :
    P * (∑ i, active u (w.get i) j) ≤ w.length := by
  simp_rw [active_sum]
  rw [sum_comm]
  have he (x : ℕ) : R * (∑ i, if x+w.get i=j then 1 else 0) ≤ w.length := by
    by_cases hx : x ≤ j
    · have hx' (i : ℕ) : x+i=j ↔ i=j-x := by omega
      simp only [hx']
      rw [← mass_sum w (fun y => if y=j-x then 1 else 0)]
      exact h.cap _
    have hx' (i : ℕ) : x+i≠j := by omega
    simp [hx']
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [Nat.mul_left_comm, mul_sum]
  have ha := sum_le_sum (s:=range u) (fun x _ => he x)
  simp only [sum_const,smul_eq_mul,card_range] at ha
  apply le_trans (Nat.mul_le_mul_left P ha)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hp

def part (b u : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∏ j ∈ range b, (f j)^(active u i j)

theorem packing (h : Windows s w b R k u) (hp : P*u ≤ R) (hr : 0<R)
    (f : ℕ → ℝ) (hf : ∀ j ∈ range b, 0 ≤ f j ∧ f j ≤ 1) :
    (∏ j ∈ range b, f j)^w.length ≤ ∏ i, (part b u f (w.get i))^P := by
  unfold part
  simp only [← prod_pow]
  rw [prod_comm]
  apply prod_le_prod₀
  · exact fun j hj => pow_nonneg (hf j hj).1 _
  intro j hj
  simp_rw [← pow_mul]
  rw [prod_pow_eq_pow_sum,← sum_mul,Nat.mul_comm]
  exact pow_le_pow_of_le_one (hf j hj).1 (hf j hj).2 (cover h hp hr j)

#print axioms cover
#print axioms packing
end DigitWindow
