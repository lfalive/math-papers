import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

namespace DigitSwitch
open Finset

def Corners (A D u v a b : ℕ) : Prop :=
  0 < A ∧ A ∣ u ∧ A ∣ v ∧ a < A ∧ b < A ∧ a ≠ b ∧ u < v ∧ u % D = v % D

def Same (B p q x y : ℕ) :=
  p / B ≠ q / B ∧ p % B ≠ q % B ∧
  p/B*B + q%B = x ∧ q/B*B + p%B = y

theorem quotient {A B u a : ℕ} (ha : a < A) (hu : A ∣ u) (hd : A ∣ B) :
    (u+a)/B = u/B := by
  obtain ⟨c,rfl⟩ := hd
  obtain ⟨k,rfl⟩ := hu
  rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,add_comm,
    Nat.add_mul_div_left _ _ (by omega : 0 < A),Nat.div_eq_of_lt ha,zero_add,
    Nat.mul_div_cancel_left _ (by omega : 0 < A)]

theorem digits {A D u v a b B : ℕ} (h : Corners A D u v a b)
    (hA : A ∣ B) (hD : B ∣ D) :
    Same B (u+b) (v+a) (u+a) (v+b) := by
  obtain ⟨_,hu,hv,ha,hb,hne,hl,he⟩ := h
  have h₂ := quotient hb hu hA
  have h₃ := quotient ha hv hA
  have hr : u % B = v % B := by
    rw [← Nat.mod_mod_of_dvd u hD,← Nat.mod_mod_of_dvd v hD,he]
  have hd : u / B ≠ v / B := by
    intro e
    have ht := Nat.div_add_mod u B
    rw [e,hr] at ht
    have := Nat.div_add_mod v B
    omega
  have r₁ := Nat.div_add_mod (u+b) B
  have r₂ := Nat.div_add_mod (v+a) B
  rw [h₂] at r₁
  rw [h₃] at r₂
  have hu' := Nat.div_add_mod u B
  have hv' := Nat.div_add_mod v B
  unfold Same
  rw [h₂,h₃,mul_comm _ B,mul_comm _ B]
  exact ⟨hd,by omega,by omega,by omega⟩

#print axioms quotient
#print axioms digits
end DigitSwitch
