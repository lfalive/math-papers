import RowLevel
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace PrimeRows
open Finset Real
variable {α : Type} (s : Finset α) (a b : α → ℝ) (C D : ℝ)

/-- Energy at scale k, with the second weight capped at 1. -/
def atLevel (k : ℕ) := ∑ i ∈ s, a i * min 1 (2^k * b i)

theorem transfer (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hc : 0 ≤ C) (hd : 1 ≤ D) (hA : Control s a C) (hB : Control s b D) (k : ℕ) :
    atLevel s a b k ≤ C*(2*log D + 2*k + 6) + atLevel s a b (k+1)/2 := by
  apply le_trans _ (add_le_add_left (level_control s a b C D hc hd hA hB k) _)
  unfold atLevel
  rw [sum_filter,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv]
  have hi' := ha i hi
  have hb' := hb i hi
  by_cases h : 1 ≤ 2^(k+1) * b i
  · rw [ite_eq_left h, min_eq_left h]
    have hm := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (2^k*b i)) hi'
    linarith
  · rw [ite_eq_right h, min_eq_right (not_le.mp h).le,pow_succ]
    have hm := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2^k*b i)) hi'
    linarith

theorem truncated (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hc : 0 ≤ C) (hd : 1 ≤ D) (hA : Control s a C) (hB : Control s b D) (k n : ℕ) :
    atLevel s a b k ≤ C*(4*log D + 4*k + 16) + (∑ i ∈ s, a i)/2^n := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero,div_one]
    have : 0 ≤ log D := log_nonneg hd
    apply le_add_of_nonneg_of_le (by positivity)
    exact sum_le_sum (fun i hi => mul_le_of_le_one_right (ha i hi) (min_le_left _ _))
  | succ n ih =>
    have h := transfer s a b C D ha hb hc hd hA hB k
    have hh := ih (k+1)
    push_cast at hh
    rw [pow_succ,← div_div]
    linarith

theorem capture (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (hc : 0 ≤ C) (hd : 1 ≤ D) (hA : Control s a C) (hB : Control s b D) :
    ∑ i ∈ s, a i * b i ≤ C*(4*log D + 16) := by
  by_contra! h
  let U := ∑ i ∈ s, a i * b i
  let V := C*(4*log D + 16)
  have hp : 0 < U-V := sub_pos.mpr h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((∑ i ∈ s, a i)/(U-V))
    (by norm_num : (1:ℝ)<2)
  have he := (div_lt_iff₀ hp).mp hn
  have ht : (∑ i ∈ s, a i)/2^n < U-V :=
    (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hj := truncated s a b C D ha (fun i hi => (hb i hi).1) hc hd hA hB 0 n
  have hz : atLevel s a b 0 = U := by
    unfold atLevel U
    exact sum_congr rfl (fun i hi => by simp [min_eq_right (hb i hi).2])
  rw [hz,Nat.cast_zero,mul_zero,add_zero] at hj
  unfold V at ht
  linarith

#print axioms capture
end PrimeRows
