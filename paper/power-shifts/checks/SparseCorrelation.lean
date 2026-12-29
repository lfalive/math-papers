import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SparseTransfer
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G]

def dot (f g : G → ℝ) := ∑ x, f x * g x
def energy (f : G → ℝ) := ∑ x, f x ^ 2
def applyShifts (a u : G → ℝ) (x : G) := ∑ y, a y * u (x+y)
def corr (f : G → ℝ) (h : G) := ∑ x, f x * f (x+h)
def tower (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | r+1 => corr (tower f r)

omit [AddCommGroup G] in
lemma energy_pos (f : G → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma shift_sum (f : G → ℝ) (a : G) : ∑ x, f (x+a) = ∑ x, f x := by
  apply sum_bij' (fun x _ => x+a) (fun y _ => y-a)
  · intros;exact mem_univ _
  · intros;exact mem_univ _
  · intros;simp
  · intros;simp
  intros;rfl

lemma product (a u : G → ℝ) : dot u (applyShifts a u) = dot a (corr u) := by
  unfold dot applyShifts corr
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma gram (a u : G → ℝ) : energy (applyShifts a u) = dot (corr a) (corr u) := by
  unfold energy applyShifts dot corr
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have ht := shift_sum (G:=G) (fun y => ∑ x, a i*u (x+i)*(a y*u (x+y))) i
  rw [← ht]
  apply sum_congr rfl
  intro h _
  have hs := shift_sum (G:=G) (fun x => a i*a (i+h)*(u x*u (x+h))) i
  rw [← hs]
  apply sum_congr rfl
  intro x _
  simp only [add_assoc,add_comm h i]
  ring

lemma square (a u : G → ℝ) : dot a (corr u) ^ 2 ≤ energy u * dot (corr a) (corr u) := by
  rw [← product,← gram]
  exact sum_mul_sq_le_sq_mul_sq univ u (applyShifts a u)

theorem lift (a u g : G → ℝ) (r : ℕ) :
    (dot g (applyShifts a u)^2)^(2^r) ≤
    (energy g)^(2^r) * (energy u)^(2^r-1) * dot (tower a (r+1)) (corr u) := by
  induction r with
  | zero =>
    simp only [pow_zero,pow_one,Nat.sub_self,mul_one,tower,← gram]
    exact sum_mul_sq_le_sq_mul_sq univ g (applyShifts a u)
  | succ r ih =>
    have h₁ := pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) _) ih 2
    rw [pow_succ 2 r,pow_mul,pow_mul]
    apply h₁.trans
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (square (tower a (r+1)) u)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
    have ht : 2^r * 2 - 1 = (2^r-1)*2+1 := by
      have := Nat.one_le_pow r 2 (by decide)
      omega
    rw [ht,pow_succ (energy u),pow_mul]
    simp only [tower]
    exact le_of_eq (by ring)

#print axioms lift
#print axioms gram
#print axioms square
end SparseTransfer
