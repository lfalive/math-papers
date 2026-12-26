import AnchorLocal389
import Joint389

/-! Individual degree prices and high-degree incident-edge estimates. -/
open Finset
namespace WoW389.Anchor
noncomputable section
open Pri.Arith

def top (i k : ℕ) := max (inc i k 2) (inc i k 3)
def incoming (h : ℕ) := if h=2 then 79562324 else if h=3 then 21032629 else 0
def ownPay (k : ℕ) := expense 0 k + expense 1 k + (k+1)*top 0 k + k*top 1 k
def totalAllow (d q : ℕ) := allowance d q 0 + loose d q*allowance d q 1 + 2*q*allowance d q 2
def meter (d q i k : ℕ) := expense i k +
  if d ≤ 11 then totalAllow d q else (k+1-i)*top i k + i*d*incoming k
def charge (d q k : ℕ) := meter d q 0 k + meter d q 1 k
def goalD (d : ℕ) := if d≤11 then digit 10 401030223940103514604103950586424849276744693625854804063037529922887060109235137027404485000000000000000000000000000000 d else 4000000000

def checkVertex (d q : ℕ) :=
  let n := loose d q
  decide (toss n (fun j => charge d q (q+j)) ≤ 2^n * (2 * goalD d))

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

theorem degree_table :
    allBelow (fun j => allBelow (checkVertex (j+3)) ((j+4)/2)) 13 = true :=
  by decide +kernel

theorem vertex_bound {d q : ℕ} (hd : 3 ≤ d) (hu : d < 16) (hq : 2*q ≤ d-1) :
    half (loose d q) (fun k => (charge d q (q+k):ℝ)) ≤ 2*goalD d := by
  have he := all_ok degree_table (d-3) (by omega)
  rw [Nat.sub_add_cancel hd] at he
  have hc := all_ok he q (by omega)
  unfold checkVertex at hc
  have h := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true hc)
  push_cast at h
  have e := toss_bound (loose d q) (fun j => charge d q (q+j)) (c:=1)
    (g:=fun j => (charge d q (q+j):ℝ)) (fun _ => by simp)
  rw [mul_one] at e
  exact le_of_mul_le_mul_left (e.trans h) (by positivity)

theorem slot_table :
    allBelow (fun i => allBelow (fun k => allBelow (fun h =>
      decide (chi i k h ≤ (top i k:ℤ) ∧ chi i k h ≤ (incoming h:ℤ))) 5) 9) 2 = true :=
  by decide +kernel

theorem slot_leaks {i : ℕ} (hi : i ≤ 1) (k h : ℕ) :
    chi i k h ≤ (top i k:ℤ) ∧ chi i k h ≤ (incoming h:ℤ) := by
  have hc := of_decide_eq_true (all_ok (all_ok (all_ok slot_table i (by omega))
    (min k 8) (by omega)) (min h 4) (by omega))
  rw [clip_chi] at hc
  have hp : top i (min k 8) = top i k := by
    simp [top,inc,c02,c03,c12,c13]
  rw [hp] at hc
  rcases le_total h 4 with hh|hh
  · rwa [min_eq_left hh] at hc
  · have hd : chi i k h = chi i k 4 := by
      simp [chi,tau,inc,show h ≠ 2 by omega,show h ≠ 3 by omega,show ¬h≤1 by omega]
    rw [hd,show incoming h = incoming 4 by
      simp [incoming,show h≠2 by omega,show h≠3 by omega]]
    rwa [min_eq_right hh] at hc

theorem point_table :
    allBelow (fun k => decide (4^k * ownPay k ≤ 4^k * 7920000000 + 30000000000 ∧
      4^k * incoming k ≤ 2000000000)) 9 = true := by decide +kernel

theorem own_cap {k : ℕ} (hk : 8 ≤ k) : ownPay k = 7678567130 ∧ incoming k = 0 := by
  have h1 : top 0 k = 0 := by
    unfold top inc c02 c03 c12 c13
    rw [min_eq_right hk]
    decide +kernel
  have h2 : top 1 k = 0 := by
    unfold top inc c02 c03 c12 c13
    rw [min_eq_right hk]
    decide +kernel
  rw [ownPay,h1,h2,mul_zero,mul_zero,add_zero,add_zero]
  simp only [expense,incoming,b0,b1,tag,min_eq_right hk,min_eq_right (by omega : 4 ≤ k),
    show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega,show k ≠ 3 by omega,↓reduceIte]
  decide +kernel

theorem point (k : ℕ) : 4^k * ownPay k ≤ 4^k * 7920000000 + 30000000000 ∧
      4^k * incoming k ≤ 2000000000 := by
  by_cases hk : k < 9
  · exact of_decide_eq_true (all_ok point_table _ hk)
  rw [(own_cap (by omega : 8 ≤ k)).1,(own_cap (by omega : 8 ≤ k)).2]
  omega

#print axioms vertex_bound
#print axioms slot_leaks
#print axioms point
end
end WoW389.Anchor
