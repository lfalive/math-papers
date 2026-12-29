import RowBias
namespace PrimeRows
open Finset

noncomputable def pairs (P T : Finset ℕ) (q : ℕ) : ℝ :=
  ((P.filter (fun p => p+q ∈ T)).card : ℝ)
noncomputable def total (P Q T : Finset ℕ) := ∑ q ∈ Q, pairs P T q
noncomputable def freq (P Q T : Finset ℕ) (z : ℂ) :=
  ∑ n ∈ T, z^n * ∑ p ∈ P with n-p ∈ Q, (z⁻¹)^p

theorem pair_signal (P Q T : Finset ℕ) (prime : ∀ q ∈ Q, Nat.Prime q)
    (z : ℂ) (hz : z ≠ 0) :
    signal Q (pairs P T) z = freq P Q T z := by
  have hh (p : ℕ) :
      (∑ q ∈ Q with p+q ∈ T, z^q) =
      ∑ n ∈ T with n-p ∈ Q, z^n * (z⁻¹)^p := by
    refine sum_bij (fun q _ => p+q) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hb, by simpa⟩
    · exact fun _ _ _ _ h => Nat.add_left_cancel h
    · intro n hn
      obtain ⟨ha,hb⟩ := mem_filter.mp hn
      have hp := (prime _ hb).pos
      exact ⟨n-p,mem_filter.mpr ⟨hb,by rwa [Nat.add_sub_of_le (by omega : p ≤ n)]⟩,by omega⟩
    intro q _
    rw [pow_add,inv_pow,mul_comm (z^p),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hz),mul_one]
  have hq (q : ℕ) : (pairs P T q : ℂ) * z^q = ∑ _p ∈ P.filter (fun p => p+q ∈ T), z^q := by
    simp [pairs]
  unfold signal freq
  simp_rw [hq,sum_filter]
  rw [sum_comm]
  conv =>
    rhs
    simp only [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simpa only [sum_filter] using hh p

theorem pairs_bound (P T : Finset ℕ) (q : ℕ) :
    0 ≤ pairs P T q ∧ pairs P T q ≤ (P.card : ℝ) := by
  unfold pairs
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_filter_le ..)⟩

theorem row_lower (P Q T D : Finset ℕ) (H E : ℝ)
    (prime : ∀ q ∈ Q, Nat.Prime q)
    (ok : ∀ m ∈ D, 0 < m ∧ Squarefree m ∧ 2*(P.card:ℝ)*m ≤ total P Q T)
    (sieve : (∑ m ∈ D, ∑ z ∈ primitiveRoots m ℂ, ‖freq P Q T z‖^2) ≤ P.card * H * E) :
    total P Q T ^ 2 * (∑ m ∈ D, (1:ℝ)/(primitiveRoots m ℂ).card) ≤ 4*P.card*H*E := by
  refine rational_lower D (fun m => primitiveRoots m ℂ) (fun _ => freq P Q T)
    (total P Q T) _ _ _ (sum_nonneg fun q _ => (pairs_bound P T q).1) ?_ ?_ sieve
  · intro m hm
    have h := (ok m hm).1
    exact ⟨_, (mem_primitiveRoots h).mpr (Complex.isPrimitiveRoot_exp m h.ne')⟩
  intro m hm
  obtain ⟨hp,hs,ht⟩ := ok m hm
  have he : ∑ z ∈ primitiveRoots m ℂ, signal Q (pairs P T) z =
      ∑ z ∈ primitiveRoots m ℂ, freq P Q T z :=
    sum_congr rfl fun z hz => pair_signal P Q T prime z
      ((mem_primitiveRoots hp).mp hz |>.ne_zero hp.ne')
  rw [← he]
  exact block_major Q _ _ prime (Nat.cast_nonneg _) (fun q _ => pairs_bound P T q) hp hs ht

#print axioms pair_signal
#print axioms row_lower
end PrimeRows
