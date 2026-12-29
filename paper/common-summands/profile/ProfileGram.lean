import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ShortProfile
open Finset

variable {ι κ : Type} (rows : Finset ι) (cols : Finset κ) (u : ι → κ → ℝ)
def inner (x y : κ → ℝ) := ∑ j ∈ cols, x j * y j
def lin (z : ι → ℝ) (j : κ) := ∑ i ∈ rows, z i * u i j

theorem gram (z : ι → ℝ) :
    inner cols (lin rows u z) (lin rows u z) =
    ∑ i ∈ rows, ∑ k ∈ rows, z i * z k * inner cols (u i) (u k) := by
  unfold inner lin
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem weighted (z : ι → ℝ) {E : ℝ}
    (h : ∀ i ∈ rows, ∑ k ∈ rows, |inner cols (u i) (u k)| ≤ E) :
    (∑ i ∈ rows, ∑ k ∈ rows, z i ^ 2 * |inner cols (u i) (u k)|) ≤
      (∑ i ∈ rows, z i^2) * E := by
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)

theorem schur (z : ι → ℝ) {E : ℝ}
    (h : ∀ i ∈ rows, ∑ k ∈ rows, |inner cols (u i) (u k)| ≤ E) :
    inner cols (lin rows u z) (lin rows u z) ≤ (∑ i ∈ rows, z i^2) * E := by
  have symm (i k : ι) : inner cols (u k) (u i) = inner cols (u i) (u k) :=
    sum_congr rfl (fun _ _ => mul_comm ..)
  have ht := weighted rows cols u z h
  have hb : 2 * inner cols (lin rows u z) (lin rows u z) ≤
      (∑ i ∈ rows, ∑ k ∈ rows, z i ^ 2 * |inner cols (u i) (u k)|) +
      (∑ k ∈ rows, ∑ i ∈ rows, z k ^ 2 * |inner cols (u k) (u i)|) := by
    rw [gram, mul_sum]
    conv => rhs;arg 2;rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    rw [symm i k]
    let v := inner cols (u i) (u k)
    change 2*(z i*z k*v) ≤ z i^2*|v| + z k^2*|v|
    rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hv]
      nlinarith only [mul_nonneg (sq_nonneg (z i-z k)) hv]
    rw [abs_of_nonpos hv]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (z i+z k)) hv]
  linarith only [hb,ht]

theorem bessel (g : κ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ i ∈ rows, ∑ k ∈ rows, |inner cols (u i) (u k)| ≤ E) :
    (∑ i ∈ rows, inner cols (u i) g ^ 2) ≤ (∑ j ∈ cols, g j^2)*E := by
  let z := fun i => inner cols (u i) g
  let T := ∑ i ∈ rows, z i ^ 2
  have he : ∑ j ∈ cols, lin rows u z j * g j = T := by
    unfold lin T
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      simp only [mul_assoc,← mul_sum]
      exact (sq (z i)).symm
  have ht := sum_mul_sq_le_sq_mul_sq cols (lin rows u z) g
  rw [he] at ht
  have hv := schur rows cols u z h
  unfold inner at hv
  simp only [← sq] at hv
  have hh := ht.trans (mul_le_mul_of_nonneg_right hv
    (sum_nonneg fun j _ => sq_nonneg (g j)))
  by_cases hp : 0 < T
  · apply le_of_mul_le_mul_left _ hp
    change T * T ≤ _
    change T^2 ≤ T * E * _ at hh
    linarith only [hh]
  have hz : T ≤ 0 := le_of_not_gt hp
  exact le_trans hz (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hE)

#print axioms schur
#print axioms bessel
end ShortProfile
