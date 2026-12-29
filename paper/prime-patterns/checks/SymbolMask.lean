import Mathlib

/- A bounded Gram factorization of a rectangular entrywise multiplier. -/
namespace SymbolMask
open Finset
variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]

noncomputable def form (K : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * x i * y j

noncomputable def mask (A : D → I → ℝ) (B : D → J → ℝ) (K : I → J → ℝ) (i : I) (j : J) : ℝ :=
  K i j * ∑ d, A d i * B d j

theorem split (A : D → I → ℝ) (B : D → J → ℝ) (K : I → J → ℝ)
    (x : I → ℝ) (y : J → ℝ) :
    form (mask A B K) x y = ∑ d, form K (fun i => A d i * x i) (fun j => B d j * y j) := by
  unfold form mask
  rw [sum_comm (s := (univ : Finset D))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset D))]
  apply sum_congr rfl
  intro j _
  rw [mul_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro d _
  ring

theorem budget {k : ℝ} (A : D → I → ℝ) (hA : ∀ i, ∑ d, (A d i)^2 ≤ k) (x : I → ℝ) :
    ∑ d, ∑ i, (A d i * x i)^2 ≤ k * ∑ i, x i ^ 2 := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  simp only [mul_pow, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hA i) (sq_nonneg _)

theorem bounded (A : D → I → ℝ) (B : D → J → ℝ) (K : I → J → ℝ)
    {k r : ℝ} (hk : 0 ≤ k)
    (hA : ∀ i, ∑ d, (A d i)^2 ≤ k) (hB : ∀ j, ∑ d, (B d j)^2 ≤ k)
    (hK : ∀ x y, form K x y ^ 2 ≤ (r ^ 2 * ∑ i, x i ^ 2) * ∑ j, y j ^ 2)
    (x : I → ℝ) (y : J → ℝ) :
    form (mask A B K) x y ^ 2 ≤ ((k*r)^2 * ∑ i, x i ^ 2) * ∑ j, y j ^ 2 := by
  rw [split]
  let X (d : D) := ∑ i, (A d i * x i)^2
  let Y (d : D) := ∑ j, (B d j * y j)^2
  have step : (∑ d, form K (fun i => A d i * x i) (fun j => B d j * y j))^2 ≤
      (∑ d, r^2 * X d) * ∑ d, Y d := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro d _
      unfold X
      positivity
    · intro d _
      unfold Y
      positivity
    · intro d _
      exact hK _ _
  rw [← mul_sum] at step
  apply step.trans
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (budget A hA x) (sq_nonneg r))
    (budget B hB y) (by positivity) (by positivity)
  exact h.trans (le_of_eq (by ring))

#print axioms split
#print axioms budget
#print axioms bounded
end SymbolMask
