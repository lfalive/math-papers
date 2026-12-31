import OpRow

/-! Coercivity follows from the total variation of the first differences. -/
namespace OptimalShift
open Finset
noncomputable section

variable {n N : ℕ} {A : ℕ → ℕ → ℝ} {f : ℕ → ℝ}

theorem pair_cost (A : ℕ → ℕ → ℝ) (z : ℕ → ℝ) (i j : ℕ) :
    2*z i*(z j*A i j) + z i^2*off A i j + z j^2*off A i j ≥
      if i=j then 2*z i^2*A i i else 0 := by
  by_cases e : i=j
  · subst j
    simp only [off,↓reduceIte]
    exact le_of_eq (by ring)
  rw [ite_eq_right e,off,ite_eq_right e]
  rcases le_total 0 (A i j) with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg (sq_nonneg (z i+z j)) h]
  rw [abs_of_nonpos h]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (z i-z j)) h]

theorem dominance (hs : ∀ i j, A i j = A j i) (z : ℕ → ℝ) {c : ℝ}
    (hr : ∀ i < n, c + ∑ j ∈ range n, off A i j ≤ A i i) :
    c * (∑ i ∈ range n, z i^2) ≤ form n z A := by
  let R i := z i^2 * ∑ j ∈ range n, off A i j
  have eq : (∑ i ∈ range n, ∑ j ∈ range n, z j^2 * off A i j) =
      ∑ j ∈ range n, R j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    unfold R
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [off,hs i j,eq_comm (a := j)]
  have bound (i) (hi : i ∈ range n) :
      2*c*z i^2 + R i ≤ 2*(z i * ∑ j ∈ range n, z j*A i j) +
        ∑ j ∈ range n, z j^2*off A i j := by
    have u := sum_le_sum (s := range n) (fun j _ => pair_cost A z i j)
    rw [sum_ite_eq,ite_eq_left hi,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at u
    unfold R
    linarith only [u,mul_le_mul_of_nonneg_right (hr i (mem_range.mp hi)) (sq_nonneg (z i))]
  have h := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,eq,←mul_sum,←mul_sum] at h
  unfold form
  linarith only [h]

theorem variation {k : ℕ} (hk : k < N) (hd : ∀ a < N, drop f (N-1-a) = drop f a)
    (down : ∀ i < k, drop f (i+1) ≤ drop f i)
    (up : ∀ i, k ≤ i → i < N-1 → drop f i ≤ drop f (i+1)) :
    (∑ r ∈ range (N-1), turn f r) = 2*(drop f 0 - drop f k) := by
  have ha : ∑ r ∈ range k, turn f r = drop f 0 - drop f k := by
    rw [←sum_range_sub']
    refine sum_congr rfl fun i hi => ?_
    rw [turn,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (down i (mem_range.mp hi)))]
  have hb : ∑ r ∈ range (N-1-k), turn f (k+r) = drop f (N-1) - drop f k := by
    have eq := sum_range_sub (fun i => drop f (k+i)) (N-1-k)
    rw [show k+(N-1-k)=N-1 by omega,Nat.add_zero] at eq
    rw [←eq]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [turn,abs_of_nonneg (sub_nonneg.mpr (up (k+i) (by omega) (by omega))),Nat.add_assoc]
  have he := hd 0 (by omega)
  rw [Nat.sub_zero] at he
  conv_lhs => rw [show N-1=k+(N-1-k) by omega,sum_range_add,ha,hb,he]
  ring

theorem kernel_lower (z : ℕ → ℝ) {k : ℕ} (hk : k < N) (hn : n ≤ N)
    (hd : ∀ a < N, drop f (N-1-a) = drop f a)
    (down : ∀ i < k, drop f (i+1) ≤ drop f i)
    (up : ∀ i, k ≤ i → i < N-1 → drop f i ≤ drop f (i+1)) :
    2*drop f k * (∑ i ∈ range n, z i^2) ≤ form n z (mixed (kernel f)) := by
  apply dominance (mixed_symm f)
  intro i hi
  have h := row_bound hd hn hi
  rw [variation hk hd down up] at h
  rw [mixed_diag]
  linarith only [h]

end
end OptimalShift

#print axioms OptimalShift.pair_cost
#print axioms OptimalShift.dominance
#print axioms OptimalShift.variation
#print axioms OptimalShift.kernel_lower
