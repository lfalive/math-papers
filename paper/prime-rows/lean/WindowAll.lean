import WindowSpread
import RowPairs
namespace PrimeRows.Amplifier
open Finset Real

theorem factor {U d : ℕ} (hu : 1 ≤ U) (hd : d < (U+1)^6) (hp : 1 ≤ d) :
    log (2*(d:ℝ)) ≤ 7*hs U := by
  have h : (d:ℝ) ≤ ((U:ℝ)+1)^6 := by exact_mod_cast hd.le
  have hU : (1:ℝ) ≤ U := by exact_mod_cast hu
  have he : 2*(d:ℝ) ≤ ((U:ℝ)+1)^7 := by
    rw [pow_succ']
    exact mul_le_mul (by linarith) h (Nat.cast_nonneg _) (by positivity)
  have he' := log_le_log (by have : 0 < (d:ℝ) := Nat.cast_pos.mpr hp; positivity) he
  rw [log_pow] at he'
  push_cast at he'
  linarith only [he',lower U]

variable (Q : Finset ℕ) (w : ℕ → ℝ)
theorem amplify {U Y : ℕ} (hu : 0 < U) (hu' : U^3 ≤ Y)
    (prime : ∀ q ∈ Q, Nat.Prime q) (hw : ∀ q ∈ Q, 0 ≤ w q) :
    (∑ q ∈ Q, w q)^2 * hs U ≤ 8*energy (grid Y) (signal Q w) := by
  have h : U ≤ Y := (Nat.le_self_pow (by decide : 3 ≠ 0) U).trans hu'
  by_cases hc : ∀ q ∈ Q, 2*w q*U ≤ ∑ t ∈ Q, w t
  · exact spread Q w hu h prime hw hc
  push Not at hc
  obtain ⟨p,hp,ht⟩ := hc
  have he := peak Q w (hu.trans_le h) hw hp
  have hf : energy (Polynomial.nthRootsFinset Y (1:ℂ)) (signal Q w) ≤ energy (grid Y) (signal Q w) :=
    sum_le_sum_of_subset_of_nonneg (complete (hu.trans_le h)) (fun _ _ _ => sq_nonneg _)
  have hy : (U:ℝ)^3 ≤ Y := by exact_mod_cast hu'
  have ht' := pow_le_pow_left₀ (sum_nonneg hw) ht.le 2
  have hx := mul_le_mul_of_nonneg_right hy (sq_nonneg (w p))
  have hn := mul_le_mul_of_nonneg_left (upper U) (sq_nonneg (∑ t ∈ Q, w t))
  have hz := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) U)
  linarith only [he,hf,hx,hn,hz,mul_nonneg (Nat.cast_nonneg (α:=ℝ) Y) (sq_nonneg (w p))]

/-- The grid already includes a full denominator, so concentration of
the weights does not require any additional directions. -/
theorem common {U Y d : ℕ} (hu : 0 < U) (hu' : U^3 ≤ Y)
    (hd : d < (U+1)^6) (hp : 1 ≤ d)
    (prime : ∀ q ∈ Q, Nat.Prime q) (hw : ∀ q ∈ Q, 0 ≤ w q) :
    (∑ q ∈ Q, w q)^2 * log (2*d) ≤ 56*energy (grid Y) (signal Q w) := by
  have ht := mul_le_mul_of_nonneg_left (factor hu hd hp) (sq_nonneg (∑ q ∈ Q, w q))
  linarith only [ht,amplify Q w hu hu' prime hw]

theorem rows (P T : Finset ℕ) {U Y d : ℕ} (hu : 0 < U) (hu' : U^3 ≤ Y)
    (hd : d < (U+1)^6) (hp : 1 ≤ d)
    (prime : ∀ q ∈ Q, Nat.Prime q) {H E : ℝ}
    (sieve : energy (grid Y) (freq P Q T) ≤ P.card*(2*H)*E) :
    total P Q T ^ 2 * log (2*d) ≤ 112*P.card*H*E := by
  have he : energy (grid Y) (signal Q (pairs P T)) = energy (grid Y) (freq P Q T) := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨m,hm,hz⟩ := mem_biUnion.mp hz
    have hm' : 0 < m := (mem_Icc.mp hm).1
    rw [pair_signal P Q T prime z ((mem_primitiveRoots hm').mp hz |>.ne_zero hm'.ne')]
  have ha := common Q (pairs P T) hu hu' hd hp prime (fun q _ => (pairs_bound P T q).1)
  rw [he] at ha
  unfold total
  linarith only [ha,sieve]

#print axioms amplify
#print axioms common
#print axioms rows
end PrimeRows.Amplifier
