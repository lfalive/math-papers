import DigitCut
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace GridCore
variable {α β : Type}

def overlap (V : Finset β) (a : β → β → ℕ) (x y : β) :=
  ∑ z ∈ V, a x z * a y z

def fourth (V : Finset β) (a : β → β → ℕ) :=
  ∑ p ∈ V ×ˢ V, (overlap V a p.1 p.2)^4

theorem cauchy (s : Finset α) (g : α → ℕ) :
    (∑ i ∈ s, g i)^2 ≤ s.card * ∑ i ∈ s, (g i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) g

theorem concentrate {D V : Finset β} (h : D ⊆ V) (a : β → β → ℕ) :
    (∑ z ∈ D, ∑ x ∈ D, a x z)^8 ≤ D.card^10 * fourth V a := by
  let W := D ×ˢ D
  let g : β × β → ℕ := fun p => overlap V a p.1 p.2
  have hh : (∑ z ∈ D, (∑ x ∈ D, a x z)^2) ≤ ∑ p ∈ W, g p := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    unfold W g
    rw [sum_product]
    apply sum_le_sum
    intro x _
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    simp only [overlap,mul_comm (a y _)]
    exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
  have h₁ := le_trans (cauchy D fun z => ∑ x ∈ D, a x z) (Nat.mul_le_mul_left _ hh)
  have h₂ := cauchy W g
  have h₃ : (∑ p ∈ W, g p ^ 2)^2 ≤ W.card * fourth V a := by
    apply le_trans (cauchy W fun p => g p ^ 2)
    apply Nat.mul_le_mul_left
    have hs : W ⊆ V ×ˢ V := product_subset_product h h
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun p : β × β => g p ^ 4) hs
      (fun _ _ _ => Nat.zero_le _))
    exact sum_le_sum fun p _ => by rw [← pow_mul]
  have hw : W.card = D.card^2 := by simp [W,sq]
  calc
    _ = ((∑ z ∈ D, ∑ x ∈ D, a x z)^2)^4 := by ring
    _ ≤ (D.card * ∑ p ∈ W, g p)^4 := Nat.pow_le_pow_left h₁ _
    _ = D.card^4 * ((∑ p ∈ W, g p)^2)^2 := by ring
    _ ≤ D.card^4 * (W.card * ∑ p ∈ W, g p ^ 2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
    _ = D.card^4 * (W.card^2 * (∑ p ∈ W, g p ^ 2)^2) := by rw [mul_pow]
    _ ≤ D.card^4 * (W.card^2 * (W.card * fourth V a)) := by gcongr
    _ = _ := by rw [hw];ring

#print axioms cauchy
#print axioms concentrate
end GridCore
