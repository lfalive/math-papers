import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
open Finset
open scoped Classical
noncomputable section
namespace DigitSwitch
variable {α β : Type} (V : Finset α) (W : Finset β) (F : α → β → Prop)
def mass := ∑ x ∈ V, (W.filter (F x)).card
def box := ∃ x ∈ V, ∃ y ∈ V, ∃ b ∈ W, ∃ c ∈ W,
    x ≠ y ∧ b ≠ c ∧ F x b ∧ F y b ∧ F x c ∧ F y c

theorem no_box (h : ¬ box V W F) :
    (mass V W F)^2 ≤ V.card * (W.card^2 + mass V W F) := by
  let a := fun x b => if F x b then (1:ℕ) else 0
  have hd (b) (hb : b ∈ W) (c) (hc : c ∈ W) :
      (∑ x ∈ V, a x b * a x c) ≤ 1 + if c = b then ∑ x ∈ V, a x b else 0 := by
    by_cases h' : c = b
    · subst c
      have hi (x : α) : a x b * a x b = a x b := by by_cases h : F x b <;> simp [a,h]
      simp only [hi,ite_true]
      omega
    rw [ite_eq_right h',add_zero]
    have he : ∑ x ∈ V, a x b * a x c = (V.filter fun x => F x b ∧ F x c).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro i _
      by_cases h₁ : F i b <;> simp [a,h₁]
    rw [he,card_le_one]
    intro x hx y hy
    obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨hy,h₃,h₄⟩ := mem_filter.mp hy
    exact by_contra fun hn => h ⟨x,hx,y,hy,b,hb,c,hc,hn,Ne.symm h',h₁,h₃,h₂,h₄⟩
  have hm : mass V W F = ∑ x ∈ V, ∑ b ∈ W, a x b := by simp only [mass,card_filter,a]
  rw [hm]
  have hc := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℕ)) (fun x => ∑ b ∈ W, a x b)
  simp only [one_mul,one_pow,sum_const,Nat.nsmul_eq_mul,mul_one] at hc
  apply le_trans hc
  apply Nat.mul_le_mul_left
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ b ∈ W, ∑ c ∈ W, (1 + if c = b then ∑ x ∈ V, a x b else 0) := by
      apply sum_le_sum
      intro b hb
      rw [sum_comm]
      apply sum_le_sum
      intro c hc
      simpa only [mul_comm] using hd b hb c hc
    _ = _ := by
      simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one]
      rw [sum_comm (s:=V)]
      congr 1
      apply sum_congr rfl
      intro b hb
      simp [hb]

theorem corners (h : V.card * (W.card^2 + mass V W F) < (mass V W F)^2) :
    box V W F := Classical.byContradiction fun e => h.not_ge (no_box V W F e)

#print axioms no_box
#print axioms corners
end DigitSwitch
