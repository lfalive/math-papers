import WindowAll
open Finset
namespace PrimeRows.Amplifier
noncomputable section

def phase (m r : ℕ) := Complex.exp (2 * Real.pi * Complex.I * ((r:ℂ)/m))
def units (m : ℕ) := (Icc 1 m).filter fun r => r.Coprime m

/-- Standard sharp additive large sieve in initial-interval coordinates. -/
def Sharp : Prop := ∀ N Q : ℕ, 1 ≤ N → 1 ≤ Q → ∀ a : ℕ → ℂ,
    (∑ q ∈ Icc 1 Q, ∑ r ∈ units q,
      ‖∑ n ∈ Icc 1 N, a n * Complex.exp (2 * Real.pi * Complex.I *
        (((r * n : ℕ) : ℝ) / (q : ℝ)))‖ ^ 2) ≤
    ((N - 1 + Q ^ 2 : ℕ) : ℝ) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2

theorem inside {m : ℕ} (h : 0 < m) : primitiveRoots m ℂ ⊆ (units m).image (phase m) := by
  intro z hz
  have h₁ := (mem_primitiveRoots h).mp hz
  obtain ⟨r,hr,hc,he⟩ := (Complex.isPrimitiveRoot_iff z m h.ne').mp h₁
  by_cases h₀ : r = 0
  · subst r
    have hm : m = 1 := by simpa using hc
    subst m
    have hz' := h₁.pow_eq_one
    rw [pow_one] at hz'
    refine mem_image.mpr ⟨1,by simp [units],?_⟩
    simp [phase,hz',Complex.exp_two_pi_mul_I]
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hr.le⟩,hc⟩,he⟩

theorem expand_phase (q r n : ℕ) :
    phase q r ^ n = Complex.exp (2 * Real.pi * Complex.I *
      (((r*n:ℕ):ℝ) / (q:ℝ))) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem initial (S : Sharp) {H Y : ℕ} (hh : 1 ≤ H) (hy : 1 ≤ Y)
    (hY : Y^2 ≤ H) (a : ℕ → ℂ) :
    (∑ z ∈ grid Y, ‖∑ n ∈ Icc 1 H, a n*z^n‖^2) ≤ 2*(H:ℝ)*∑ n ∈ Icc 1 H, ‖a n‖^2 := by
  have hd : (Icc 1 Y : Set ℕ).PairwiseDisjoint fun m => primitiveRoots m ℂ :=
    fun _ _ _ _ hne => IsPrimitiveRoot.disjoint hne
  rw [grid,sum_biUnion hd]
  refine le_trans ?_ ((S H Y hh hy a).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _)))
  · apply sum_le_sum
    intro m hm
    apply le_trans (sum_le_sum_of_subset_of_nonneg (inside (mem_Icc.mp hm).1)
      (fun _ _ _ => sq_nonneg _))
    apply le_trans (sum_image_le_of_nonneg (fun _ _ => sq_nonneg _))
    simp only [expand_phase,le_refl]
  exact_mod_cast (show H-1+Y^2 ≤ 2*H by omega)

#print axioms inside
#print axioms initial
end
end PrimeRows.Amplifier
