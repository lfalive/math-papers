import JRows
import JLoss

open Finset Real
open PrimePairSieve (euler euler_bounds harmonic_wheel trunc)
noncomputable section
namespace ShiftBatch.Triple

lemma cubic {q : ℕ} (h : 7 ≤ q) : (euler q)^3 ≤ 1+rate q := by
  have a : (7:ℝ) ≤ q := by exact_mod_cast h
  have x : (0:ℝ)<q := by linarith
  have y : (0:ℝ)<q-3 := by linarith
  have z : (0:ℝ)<q-1 := by linarith
  unfold euler rate
  rw [show (1:ℝ)-(q:ℝ)⁻¹ = (q-1)/q by field_simp]
  field_simp
  nlinarith

lemma enough {n i z : ℕ} (hz : 1 < z) (hl : 4 ≤ log n) (hd : 0 < disc n i)
    (hd' : disc n i ≤ n^5) :
    let P := primes z (disc n i)
    1 ≤ mass P (z^12) ∧ (log z)^3 ≤ overhead n ^ 3 * (2*mass P (z^12)) := by
  intro P
  have hs : P ⊆ z.primesLE := sdiff_subset
  have hp (q) (h : q ∈ P) := (prop hd h).2.1
  constructor
  · have hem : (∅ : Finset ℕ) ∈ trunc P (z^12) :=
      mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
        simpa [PrimePairSieve.period] using (Nat.one_le_pow 12 z (by omega))⟩
    have hw := single_le_sum (f:=wt) (fun S hS => wt_nn fun q hq =>
      hp q (PrimePairSieve.trunc_sub hS hq)) hem
    simpa [wt,mass] using hw
  have ha : z.primesLE \ P ⊆ (disc n i).primeFactors := by
    intro q hq
    obtain ⟨he,hf⟩ := mem_sdiff.mp hq
    exact of_not_not fun hh => hf (mem_sdiff.mpr ⟨he,hh⟩)
  have hr := removed hl hd hd' ha
  have hw := harmonic_wheel z
  rw [← prod_sdiff hs] at hw
  have hq (q) (h : q ∈ P) : 0 ≤ euler q := (euler_bounds (prop hd h).1).1
  have hh := hw.trans (mul_le_mul_of_nonneg_right hr (prod_nonneg hq))
  apply le_trans (pow_le_pow_left₀ (log_natCast_nonneg z) hh 3)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by unfold overhead; positivity)
  apply le_trans _ (trunc_keeps_half hz hs hp)
  rw [← prod_pow]
  exact prod_le_prod₀ (fun q h => pow_nonneg (hq q h) _) (fun q h => cubic (hp q h))

lemma rows_cap {n i z : ℕ} (hn : 60 ≤ n) (hl : 4 ≤ log n) (hz : 1 < z) (hu : 6*z ≤ n)
    (ht : z^48 ≤ n) (ha : log n ≤ 96*log z) (hi : 8*i ≤ n) (h₁ : 1 ≤ i) :
    ((rows n i).card:ℝ)*(log n)^3 ≤ (4*96^3*(overhead n)^3)*n := by
  obtain ⟨hd,hd'⟩ := disc_bound hn h₁ hi
  let m := mass (primes z (disc n i)) (z^12)
  obtain ⟨hm,he⟩ := enough hz hl hd hd'
  change 1 ≤ m at hm
  change _ ≤ overhead n ^ 3 * (2*m) at he
  have hb := apply_sieve hi hu hd
  have hf : ((z^12:ℕ):ℝ)^4 ≤ n := by
    exact_mod_cast (by rw [← pow_mul];exact ht : (z^12)^4 ≤ n)
  have hc : ((rows n i).card:ℝ)*m ≤ 2*n := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < m)
    change _ * m^2 ≤ _ * m + _ at hb
    linarith only [hb,hf,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) n)]
  have hw := pow_le_pow_left₀ (log_natCast_nonneg n) ha 3
  rw [mul_pow] at hw
  calc
    _ ≤ (rows n i).card * (96^3*(overhead n^3*(2*m))) := by
          exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left he (by norm_num))) (Nat.cast_nonneg _)
    _ = (2*96^3*overhead n^3)*((rows n i).card*m) := by ring
    _ ≤ (2*96^3*overhead n^3)*(2*n) := mul_le_mul_of_nonneg_left hc (by unfold overhead; positivity)
    _ = _ := by ring

end ShiftBatch.Triple
