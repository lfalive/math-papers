import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace GridFrequency
variable {q B x y : ℕ} {a b : ℤ} {α : ℝ}

theorem denominator (h₁ : |q*α + q*x - B*a| ≤ 1/3)
    (h₂ : |q*α + q*y - B*b| ≤ 1/3) (h : x ≤ y) :
    B ∣ q*(y-x) := by
  have hr : |(q:ℝ)*((y:ℝ)-x) - B*((b:ℝ)-a)| < 1 := by
    rw [abs_lt]
    obtain ⟨hu,hv⟩ := abs_le.mp h₁
    obtain ⟨hw,hz⟩ := abs_le.mp h₂
    constructor <;> linarith
  have hi : |(q:ℤ)*((y:ℤ)-x) - B*(b-a)| < 1 := by exact_mod_cast hr
  rw [abs_lt] at hi
  have hh : (q:ℤ)*((y:ℤ)-x) = B*(b-a) := by omega
  have hd : (B:ℤ) ∣ ((q*(y-x):ℕ):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_sub h]
    exact ⟨b-a,hh⟩
  exact_mod_cast hd

theorem divide (hb : 0 < B) (h : B ∣ q*(y-x)) :
    B / B.gcd q ∣ y-x := by
  have hg : 0 < B.gcd q := Nat.gcd_pos_of_pos_left q hb
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left B q),←mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right B q)]
  exact h

theorem count (S : Finset ℕ) (hb : 0 < B) (hS : ∀ x ∈ S, x < B)
    (hf : ∀ x ∈ S, ∃ a : ℤ, |q*α + q*x - B*a| ≤ 1/3) :
    S.card ≤ B.gcd q := by
  let g := B.gcd q
  let k := B/g
  have hg : g*k=B := Nat.mul_div_cancel' (Nat.gcd_dvd_left B q)
  have hk : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hg;omega
  have hin {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (he : x/k = y/k) (h : x ≤ y) : x = y := by
    obtain ⟨a,ha⟩ := hf x hx
    obtain ⟨b,hb'⟩ := hf y hy
    have hd : k ∣ y-x := divide hb (denominator ha hb' h)
    have hy' := (Nat.div_lt_iff_lt_mul hk).mp (show y/k < x/k+1 by omega)
    rw [add_mul,one_mul] at hy'
    have hx' := Nat.div_mul_le_self x k
    by_contra! hn
    have hw := Nat.le_of_dvd (show 0 < y-x by omega) hd
    omega
  change S.card ≤ g
  rw [← card_range g]
  apply card_le_card_of_injOn (fun x => x/k)
  · intro x hx
    change x/k ∈ range g
    rw [mem_range,Nat.div_lt_iff_lt_mul hk,hg]
    exact hS x hx
  intro x hx y hy he
  rcases le_total x y with h|h
  · exact hin hx hy he h
  exact (hin hy hx he.symm h).symm

#print axioms denominator
#print axioms divide
#print axioms count
end GridFrequency
