import SparseTriple
import SparseSquares

namespace SparseTransfer
open Finset

noncomputable def harmonic (H : ℕ) := ∑ j ∈ Icc 1 H, (j:ℝ)⁻¹

lemma box_sum (H : ℕ) : ∑ r ∈ box H, (vol r : ℝ)⁻¹ = harmonic H ^ 3 := by
  rw [pow_succ,sq]
  simp only [box,sum_product,harmonic,vol,Nat.cast_mul,mul_inv_rev,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

lemma mean_square (H : ℕ) :
    ∑ t ∈ Icc 1 H, (t.divisors.card : ℝ)^2 ≤ H * harmonic H ^ 3 := by
  have hp (n : ℕ) (hn : n ∈ Icc 1 H) :
      (n.divisors.card:ℝ)^2 ≤ ∑ r ∈ box H, if vol r ∣ n then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_pow]
    exact Nat.cast_le.mpr (pair_count hn)
  refine (sum_le_sum hp).trans ?_
  rw [sum_comm,← box_sum,mul_sum]
  apply sum_le_sum
  intro r hr
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,mult_count,←div_eq_mul_inv]
  have h : 0 < (vol r:ℝ) := by
    simp only [box,mem_product,mem_Icc] at hr
    apply Nat.cast_pos.mpr
    exact Nat.mul_pos (Nat.mul_pos hr.1.1 hr.2.1.1) hr.2.2.1
  rw [le_div_iff₀ h,← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.div_mul_le_self H _)

theorem no_divisors (J : ℕ) : divisorCost J ≤ (J:ℝ)^2 * (1 + 2 * harmonic (J^2) ^ 3) := by
  have h := mean_square (J^2)
  rw [Nat.cast_pow] at h
  rw [divisorCost]
  linarith only [h]

lemma harmonic_mono {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h⟩
  intro i _ _
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

lemma dyadic (k : ℕ) : harmonic (2^k) ≤ (k:ℝ) + 1 := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    let H : ℕ := 2^k
    have hp : (0:ℝ) < H := Nat.cast_pos.mpr (Nat.one_le_pow k 2 (by decide))
    have ht : Icc 1 (2^(k+1)) = Icc 1 H ∪ Icc (H+1) (2*H) := by
      ext i
      rw [pow_succ]
      simp only [H,mem_Icc,mem_union]
      omega
    have hu : (∑ i ∈ Icc (H+1) (2*H), (i:ℝ)⁻¹) ≤ 1 := by
      have hh : (Icc (H+1) (2*H)).card = H := by rw [Nat.card_Icc];omega
      calc
        _ ≤ ∑ _ ∈ Icc (H+1) (2*H), (H:ℝ)⁻¹ := by
          apply sum_le_sum
          intro j hj
          have := (mem_Icc.mp hj).1
          simpa using one_div_le_one_div_of_le hp (Nat.cast_le.mpr (show H ≤ j by omega))
        _ = 1 := by rw [sum_const,hh,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
    rw [harmonic,ht,Nat.cast_succ]
    exact (union_bound _ _ _ (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans
      (add_le_add ih hu)

#print axioms dyadic
#print axioms mean_square
#print axioms no_divisors
end SparseTransfer
