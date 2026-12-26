import Plant389

/-! Two quota plans with arbitrary relative weights and common prices. -/
open Finset SimpleGraph
namespace WoW389.Quotas
open Pri.Arith WoW389.Tree

structure Scheme where
  n : ℕ
  m : ℕ
  a : ℕ
  goal : ℕ
  y : ℕ
  u : ℕ
  w : ℕ
  v : ℕ
  t : ℕ
  lowFee : ℕ
  data : ℕ

namespace Scheme
variable (s : Scheme)

def left : Plan := ⟨0,2,s.y⟩
def right : Plan := ⟨1,0,s.u⟩
def leftWeight := s.w * copies s.n s.right
def rightWeight := s.v * copies s.n s.left
def total := s.leftWeight * copies s.n s.left + s.rightWeight * copies s.n s.right
def paid := s.leftWeight * (copies s.n s.left * fixed s.left) +
  s.rightWeight * (copies s.n s.right * fixed s.right)
def value (d i h : ℕ) :=
  s.leftWeight * charge s.n s.left d i h + s.rightWeight * charge s.n s.right d i h

def price (d : ℕ) := digit 11 s.data d
def priceAt (d : ℕ) := s.t + (if d≤2 then s.lowFee else 0) + s.price d
def money := (s.n-1)*s.t + s.a*s.lowFee + s.m*acc s.price s.n
def affordable := s.paid + s.total*s.money < s.total*(S*s.goal + s.price 3)

instance : Decidable s.affordable := by unfold affordable; infer_instance

def row (d : ℕ) :=
  allBelow (fun i => allBelow (fun h =>
    decide (i+h ≤ 3 → i+h ≤ d → 1-i+(d-i-h) ≤ s.n-4 →
      s.value d i h ≤ s.total*s.priceAt d)) 4) 2
def covers (start len : ℕ) := allBelow (fun j => s.row (start+j)) len = true
instance (i j : ℕ) : Decidable (s.covers i j) := by unfold covers; infer_instance

theorem price_bound {d i h : ℕ} (he : s.row d = true) (hi : i ≤ 1)
    (hr : i+h ≤ 3) (hd : i+h ≤ d) (ht : 1-i+(d-i-h) ≤ s.n-4) :
    s.value d i h ≤ s.total*s.priceAt d :=
  of_decide_eq_true (all_ok (all_ok he i (by omega)) h (by omega)) hr hd ht

theorem below_of_all {f : ℕ → Bool} {n : ℕ} (h : ∀ j, j < n → f j = true) :
    allBelow f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun j hj => h j (by omega))⟩

theorem covers_append {i u v : ℕ} (hu : s.covers i u) (hv : s.covers (i+u) v) :
    s.covers i (u+v) := by
  unfold covers at *
  apply below_of_all
  intro j hj
  by_cases hj' : j<u
  · exact all_ok hu j hj'
  have h := all_ok hv (j-u) (by omega)
  rw [show i+u+(j-u) = i+j by omega] at h
  exact h

theorem ready (he : s.covers 0 s.n) {d : ℕ} (hd : d < s.n) : s.row d = true := by
  unfold covers at he
  have h := all_ok he d hd
  simpa only [zero_add] using h

#print axioms price_bound
#print axioms covers_append
end Scheme
end WoW389.Quotas
