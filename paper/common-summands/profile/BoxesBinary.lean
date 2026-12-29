import BoxesKeys

namespace ShortProfile
open Finset
def point (j x : ℕ) := 2*(x/2^j)
def bound (j y : ℕ) := if (y/2^j)%2=1 then 2*(y/2^j-1) else 1

theorem split_at (x y j : ℕ) :
    (if x/2^j < y/2^j then (1:ℝ) else 0) =
    (if x/2^(j+1) < y/2^(j+1) then (1:ℝ) else 0) +
    (if point j x = bound j y then (1:ℝ) else 0) := by
  simp only [point,bound,pow_succ,← Nat.div_div_eq_div_mul]
  have aux (a b : ℕ) :
      (if a < b then (1:ℝ) else 0) = (if a/2 < b/2 then (1:ℝ) else 0) +
      (if 2*a = (if b%2=1 then 2*(b-1) else 1) then (1:ℝ) else 0) := by
    have h₁ := Nat.zero_le (a/2)
    have h₂ := Nat.zero_le (b/2)
    split_ifs <;> norm_num1 <;> omega
  exact aux (x/2^j) (y/2^j)

theorem telescope (x y J : ℕ) :
    (if x < y then (1:ℝ) else 0) =
    (if x/2^J < y/2^J then (1:ℝ) else 0) +
    ∑ j ∈ range J, if point j x = bound j y then (1:ℝ) else 0 := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [ih,split_at x y j,sum_range_succ]
    ring

theorem binary (x y J : ℕ) (hy : y < 2^J) :
    (∑ j ∈ range J, if point j x = bound j y then (1:ℝ) else 0) =
    if x < y then (1:ℝ) else 0 := by
  have h := telescope x y J
  rw [Nat.div_eq_of_lt hy,ite_eq_right (Nat.not_lt_zero _),zero_add] at h
  exact h.symm

def grid (J K : ℕ) := (range J) ×ˢ (range K)

theorem rectangle (x y s t J K : ℕ) (hy : y < 2^J) (ht : t < 2^K) :
    (∑ b ∈ grid J K, if (point b.1 x,point b.2 s) = (bound b.1 y,bound b.2 t)
      then (1:ℝ) else 0) = (if x < y ∧ s < t then (1:ℝ) else 0) := by
  have h := congrArg₂ (· * ·) (binary x y J hy) (binary s t K ht)
  rw [sum_mul_sum] at h
  have aux (p q : Prop) [Decidable p] [Decidable q] :
      (if p then (1:ℝ) else 0) * (if q then (1:ℝ) else 0) =
      if p ∧ q then (1:ℝ) else 0 := by by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  simpa only [grid,sum_product,Prod.mk.injEq,aux] using h

#print axioms binary
#print axioms rectangle
end ShortProfile
