import WindowPeak
import WindowHarmonic
open Finset Polynomial
namespace PrimeRows.Amplifier
noncomputable section

def grid (Y : ℕ) := (Icc 1 Y).biUnion fun m => primitiveRoots m ℂ

theorem complete {Y : ℕ} (hy : 0 < Y) : nthRootsFinset Y (1:ℂ) ⊆ grid Y := by
  rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  intro z hz
  obtain ⟨m,hm,hz⟩ := mem_biUnion.mp hz
  have hd := Nat.dvd_of_mem_divisors hm
  exact mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,Nat.le_of_dvd hy hd⟩,hz⟩

theorem fits (Y : ℕ) : (grid Y).card ≤ Y^2 := by
  unfold grid
  apply le_trans card_biUnion_le
  calc
    _ ≤ ∑ _ ∈ Icc 1 Y, Y := sum_le_sum (fun m hm => by
      rw [Complex.card_primitiveRoots]
      exact (Nat.totient_le m).trans (mem_Icc.mp hm).2)
    _ = _ := by simp [Nat.card_Icc,pow_two]

theorem sum_lower {U Y : ℕ} (h : U ≤ Y) (f : ℂ → ℂ) :
    (∑ m ∈ sf U, ∑ z ∈ primitiveRoots m ℂ, ‖f z‖^2) ≤ energy (grid Y) f := by
  have hd : (sf U : Set ℕ).PairwiseDisjoint fun m => primitiveRoots m ℂ :=
    fun _ _ _ _ hne => IsPrimitiveRoot.disjoint hne
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro z hz
  obtain ⟨m,hm,hz⟩ := mem_biUnion.mp hz
  obtain ⟨hp,ht⟩ := mem_Icc.mp (mem_filter.mp hm).1
  exact mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨hp,ht.trans h⟩,hz⟩

variable (Q : Finset ℕ) (w : ℕ → ℝ)
theorem spread {U Y : ℕ} (hu : 0 < U) (h : U ≤ Y)
    (prime : ∀ q ∈ Q, Nat.Prime q) (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hc : ∀ q ∈ Q, 2*w q*U ≤ ∑ t ∈ Q, w t) :
    (∑ q ∈ Q, w q)^2 * hs U ≤ 8*energy (grid Y) (signal Q w) := by
  let M := ∑ q ∈ Q, w q
  have hM : 0 ≤ M := sum_nonneg hw
  have hU : (0:ℝ) < U := Nat.cast_pos.mpr hu
  let B := M/(2*U)
  have hb : 0 ≤ B := by unfold B;positivity
  have hq (q : ℕ) (hm : q ∈ Q) : 0 ≤ w q ∧ w q ≤ B :=
    ⟨hw _ hm,(le_div_iff₀ (by positivity)).mpr (by linarith only [hc q hm])⟩
  have hr (m : ℕ) (hm : m ∈ sf U) : M^2*(m:ℝ)⁻¹ ≤ 4*energy (primitiveRoots m ℂ) (signal Q w) := by
    obtain ⟨hm,hf⟩ := mem_filter.mp hm
    obtain ⟨hp,ht⟩ := mem_Icc.mp hm
    have hn : (primitiveRoots m ℂ).Nonempty :=
      ⟨_, (mem_primitiveRoots hp).mpr (Complex.isPrimitiveRoot_exp m (Nat.ne_of_gt hp))⟩
    have hk : 2*B*m ≤ M := by
      have hc' : (m:ℝ) ≤ U := by exact_mod_cast ht
      apply le_trans (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2*B))
      unfold B
      field_simp
      exact le_rfl
    rw [← div_eq_mul_inv]
    apply le_trans _ (lower_block _ hn _ _ hM (block_major Q w B prime hb hq hp hf hk))
    apply div_le_div_of_nonneg_left (sq_nonneg _) (Nat.cast_pos.mpr (card_pos.mpr hn))
    rw [Complex.card_primitiveRoots]
    exact Nat.cast_le.mpr (Nat.totient_le _)
  have hh := sum_le_sum hr
  rw [← mul_sum,← mul_sum] at hh
  have h₁ := mul_le_mul_of_nonneg_left (harmonic_split U hu) (sq_nonneg M)
  have h₂ := sum_lower h (signal Q w)
  change M^2 * _ ≤ _
  unfold energy at *
  linarith only [hh,h₁,h₂]

#print axioms complete
#print axioms fits
#print axioms spread
end
end PrimeRows.Amplifier
