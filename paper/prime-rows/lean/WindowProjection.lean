import WindowVector
open Finset Module
open scoped InnerProductSpace
namespace PrimeRows.Amplifier
noncomputable section
variable {N H Y : ℕ} {T : Finset ℕ}

def basisSet (Y : ℕ) (P : Finset ℕ) :=
  Submodule.span ℂ (Set.range (fun z : ↥(grid Y) => test P z.val))

theorem size (Y : ℕ) (P : Finset ℕ) : finrank ℂ (basisSet Y P) ≤ Y^2 := by
  have he := finrank_range_le_card (R:=ℂ) (fun z : ↥(grid Y) => test P z.val)
  rw [Fintype.card_coe] at he
  exact he.trans (fits Y)

def captureRow (Y : ℕ) (P Q : Finset ℕ) (n : ℕ) :=
  (basisSet Y P).starProjection (reflected P Q n)

theorem exact_phase (P Q T : Finset ℕ) {z : ℂ} (hz : z ∈ grid Y) :
    freq P Q T z = ⟪test P z,∑ n ∈ T, z^n • captureRow Y P Q n⟫_ℂ := by
  have hm : test P z ∈ basisSet Y P := Submodule.subset_span
    (show test P z ∈ Set.range (fun s : ↥(grid Y) => test P s.val) from ⟨⟨z,hz⟩,rfl⟩)
  rw [inner_sum]
  unfold freq
  apply sum_congr rfl
  intro n _
  have he : ⟪test P z,reflected P Q n - captureRow Y P Q n⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm]
    exact Submodule.starProjection_inner_eq_zero _ _ hm
  rw [inner_sub_right,sub_eq_zero] at he
  rw [inner_smul_right,← he,apply_test]

theorem projected_sieve (S : Sharp) (hh : 1 ≤ H) (hy : 1 ≤ Y) (hY : Y^2 ≤ H)
    (ht : T ⊆ Ioc N (N+H)) (P Q : Finset ℕ) :
    energy (grid Y) (freq P Q T) ≤
      P.card*(2*(H:ℝ))*(∑ n ∈ T, ‖captureRow Y P Q n‖^2) := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (vector S hh hy hY ht (captureRow Y P Q))
    (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  rw [exact_phase P Q T hz]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2) ?_
  rw [mul_pow,length P hz]

theorem bound (S : Sharp) {U d : ℕ} (hu : 0 < U) (hu' : U^3 ≤ Y) (hd : d < (U+1)^6)
    (hp : 1 ≤ d) (hY : Y^2 ≤ H) (ht : T ⊆ Ioc N (N+H)) (P Q : Finset ℕ)
    (prime : ∀ q ∈ Q, Nat.Prime q) :
    total P Q T ^ 2 * Real.log (2*d) ≤ 112*P.card*(H:ℝ)*(∑ n ∈ T, ‖captureRow Y P Q n‖^2) := by
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hu'
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hY
  exact rows Q P T hu hu' hd hp prime (projected_sieve S hh hy hY ht P Q)

#print axioms size
#print axioms exact_phase
#print axioms bound
end
end PrimeRows.Amplifier
