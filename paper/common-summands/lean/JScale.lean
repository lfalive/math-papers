import Mathlib

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ShiftBatch

def twins : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1

def Y (n : ℕ) : ℝ := 2 * twins *
  (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(log n)^2

def H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊

def C (n : ℕ) := (range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime

lemma twins_pos : 0 < twins := by
  let f (p : Nat.Primes) := if 2 < p.1 then 1/((p.1:ℝ)-1)^2 else 0
  have h : Summable f := by
    have hi : Function.Injective (fun p : Nat.Primes => p.val - 1) := by
      intro a b hab
      apply Subtype.ext
      change a.val - 1 = b.val - 1 at hab
      have := a.property.two_le
      have := b.property.two_le
      omega
    apply Summable.of_nonneg_of_le _ _ ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hi)
    · intro p; unfold f; split <;> positivity
    · intro p
      change _ ≤ 1/(((p.val-1:ℕ):ℝ)^2)
      rw [Nat.cast_sub p.property.one_le,Nat.cast_one]
      unfold f
      split
      · exact le_rfl
      · positivity
  have hp (p : Nat.Primes) : 0 < 1 + (-f p) := by
    unfold f
    split
    · rename_i hp
      have he : (2:ℝ) < p.val := by exact_mod_cast hp
      have ht : 1 < ((p.val:ℝ)-1)^2 := by nlinarith
      linarith [(div_lt_one (by linarith : 0 < ((p.val:ℝ)-1)^2)).mpr ht]
    · norm_num
  have he : twins = ∏' p : Nat.Primes, (1+(-f p)) := by
    apply tprod_congr
    intro p; unfold f; split <;> simp [sub_eq_add_neg]
  rw [he,← Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable h.neg)]
  exact exp_pos _

lemma weight (n : ℕ) : 2*twins*n/(log n)^2 ≤ Y n := by
  have h := twins_pos
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_prod₀
  intro p hp
  have hh : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact (one_le_div (by linarith)).mpr (by linarith)

lemma prime_cap : ∀ᶠ n : ℕ in atTop, (n.primesLE.card:ℝ)*log n ≤ 2*n := by
  filter_upwards [eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1/2 by norm_num))] with n hn h
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_natCast,le_div_iff₀ (log_pos hp)] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  apply h.trans
  have hf : log 4 ≤ (3:ℝ)/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma short : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 8*H n ≤ n := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^(3/5:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually_ge_atTop 8,eventually_ge_atTop 4] with n hn hn'
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hn',?_⟩
  have ht : (H n:ℝ) ≤ (n:ℝ)^(2/5:ℝ) := Nat.floor_le (by positivity)
  have he := mul_le_mul hn ht (Nat.cast_nonneg _) (by positivity)
  rw [← rpow_add hp,show (3/5:ℝ)+2/5 = 1 by norm_num,rpow_one] at he
  exact_mod_cast he

end ShiftBatch
