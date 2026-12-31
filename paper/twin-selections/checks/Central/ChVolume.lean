import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Discrete antiderivatives for the ranks of a product of finite chains.
Arguments are signed integers, so the formulas also apply below rank zero. -/
open Finset
namespace ChainCount

def cone (d : ℕ) (x : ℤ) : ℤ :=
  if x < 0 then 0 else ((x.toNat + d).choose d : ℤ)

def box (n d L : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ range (n+1), (-1:ℤ)^i * (n.choose i : ℤ) * cone d (x - i * (L:ℤ))

def strip (n L : ℕ) (r k : ℤ) : ℤ :=
  box n n L r - box n n L (r-k)

def slab (n L : ℕ) (r k a : ℤ) : ℤ :=
  box n (n+1) L r - box n (n+1) L (r-k) -
    box n (n+1) L (r-a) + box n (n+1) L (r-k-a)

def Mid (r t : ℤ) : Prop := 2*r ≤ t ∧ t < 2*r+2

theorem cone_step (d : ℕ) (x : ℤ) :
    cone (d+1) x - cone (d+1) (x-1) = cone d x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [cone, hx, show x-1 < 0 by omega]
  · subst x
    simp [cone]
  · simp only [cone,ite_eq_right (show ¬x<0 by omega),ite_eq_right (show ¬x-1<0 by omega)]
    rw [show x.toNat + (d+1) = (x.toNat+d).succ by omega,
        Nat.choose_succ_succ, show (x-1).toNat+(d+1)=x.toNat+d by omega,
        Nat.cast_add, add_sub_cancel_right]

theorem box_step (n d L : ℕ) (x : ℤ) :
    box n (d+1) L x - box n (d+1) L (x-1) = box n d L x := by
  unfold box
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,show x-1-i*(L:ℤ)=x-i*(L:ℤ)-1 by ring,cone_step]

theorem box_add (n d L : ℕ) (x : ℤ) :
    box (n+1) d L x = box n d L x - box n d L (x-L) := by
  let g (i : ℕ) := (-1:ℤ)^i * (n.choose i : ℤ) * cone d (x - i * (L:ℤ))
  have eg : ∑ i ∈ range (n+1), g (i+1) + g 0 = box n d L x := by
    rw [← sum_range_succ',sum_range_succ]
    simp only [g,box,Nat.choose_eq_zero_of_lt (show n<n+1 by omega),Nat.cast_zero,
      mul_zero, zero_mul, add_zero]
  rw [← eg]
  unfold box
  rw [sum_range_succ' _ (n+1)]
  rw [add_sub_right_comm,←sum_sub_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) ?_
  · unfold g
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_add,Nat.cast_one,pow_succ,
      show x-((i:ℤ)+1)*(L:ℤ)=x-L-i*(L:ℤ) by ring]
    ring
  · simp [g]

theorem slab_step (n L : ℕ) (r k a : ℤ) :
    slab n L r k a =
      strip n L r (k+a-1) + slab n L (r-1) (k-1) (a-1) := by
  unfold slab strip
  rw [← box_step n n L r, ← box_step n n L (r-(k+a-1))]
  rw [show r-1-(k-1)=r-k by ring, show r-1-(a-1)=r-a by ring,
      show r-k-(a-1)=r-(k+a-1) by ring, show r-(k+a-1)-1=r-k-a by ring]
  ring

theorem slab_add (n L : ℕ) (r k : ℤ) :
    slab n L r k L = strip (n+1) L r k := by
  unfold slab strip
  rw [box_add, box_add (x:=r-k)]
  ring

theorem slab_zero (n L : ℕ) (r k : ℤ) :
    slab n L r k 0 = 0 ∧ slab n L r 0 k = 0 := by
  simp [slab]

theorem strip_nil (L : ℕ) (r k : ℤ) (h : 0 < k) (hr : Mid r (k-1)) :
    strip 0 L r k = 1 := by
  unfold Mid at hr
  simp [strip,box,cone,show ¬r<0 by omega, show r-k<0 by omega]

end ChainCount

#print axioms ChainCount.cone_step
#print axioms ChainCount.box_step
#print axioms ChainCount.box_add
#print axioms ChainCount.slab_step
#print axioms ChainCount.slab_add
#print axioms ChainCount.slab_zero
#print axioms ChainCount.strip_nil
