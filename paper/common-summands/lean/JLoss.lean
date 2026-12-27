import JWheel

open Finset Real PrimePairSieve
noncomputable section
namespace ShiftBatch

def overhead (n : ℕ) := (2*(1+8*log (log n)))^2*exp 10

lemma large_factors {n d : ℕ} (hn : 4 ≤ log n)
    (hd : 0 < d) (hle : d ≤ n^5) {P : Finset ℕ}
    (hs : P ⊆ d.primeFactors) (hp : ∀ p ∈ P, log n < p) :
    (∏ p ∈ P, euler p) ≤ exp 10 := by
  have hl : 0 < log n := by linarith
  have hw (p) (h : p ∈ P) : euler p ≤ exp ((2/log n)*log p) := by
    have hq := hp p h
    have hp0 : (0:ℝ) < p := by linarith
    have hc : 1 ≤ log p := by
      rw [← exp_le_exp,exp_log hp0]
      linarith [Real.exp_one_lt_d9]
    refine le_trans ?_ (add_one_le_exp _)
    have hy : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    unfold euler
    rw [inv_le_iff_one_le_mul₀ hy]
    field_simp
    nlinarith
  have hsum : (∑ p ∈ P, log p) ≤ 5*log n := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log p) hs (fun p _ _ => log_natCast_nonneg p))
    rw [← log_prod (fun p h => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero),← Nat.cast_prod]
    have h := Nat.prod_primeFactors_dvd d
    have eq := log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos h hd : (0:ℝ) < (∏ p ∈ d.primeFactors, p : ℕ))
      (by exact_mod_cast (Nat.le_of_dvd hd h).trans hle :
        ((∏ p ∈ d.primeFactors, p : ℕ):ℝ) ≤ (n:ℝ)^5)
    simpa only [log_pow,Nat.cast_ofNat] using eq
  have he := prod_le_prod₀ (fun p h => (euler_bounds (Nat.prime_of_mem_primeFactors (hs h))).1) hw
  apply he.trans
  rw [← Real.exp_sum,← mul_sum,exp_le_exp]
  calc
    _ ≤ (2/log n)*(5*log n) := by gcongr
    _ = 10 := by field_simp; ring

lemma removed {n d : ℕ} (hn : 4 ≤ log n)
    (hd : 0 < d) (hle : d ≤ n^5) {P : Finset ℕ}
    (hs : P ⊆ d.primeFactors) :
    (∏ p ∈ P, euler p) ≤ overhead n := by
  let U := P.filter fun p : ℕ => (p:ℝ) ≤ log n
  have hu : U ⊆ P := filter_subset _ _
  have hz : U ⊆ (⌊log n⌋₊).primesLE := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hy,Nat.prime_of_mem_primeFactors (hs hx)⟩
  have hl : 1 < ⌊log n⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hq := Wheel.small hl hz
  have hw : (∏ p ∈ U, euler p) ≤ (2*(1+8*log (log n)))^2 := by
    apply hq.trans
    gcongr
    exact Nat.floor_le (by linarith)
  have ha : ∀ p ∈ P \ U, log n < p := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge fun h => hy (mem_filter.mpr ⟨hx,h⟩)
  have hb := large_factors hn hd hle (Subset.trans sdiff_subset hs) ha
  rw [← prod_sdiff hu,mul_comm]
  exact mul_le_mul hw hb (prod_nonneg fun p h =>
    (euler_bounds (Nat.prime_of_mem_primeFactors (hs (mem_sdiff.mp h).1))).1) (sq_nonneg _)

end ShiftBatch
