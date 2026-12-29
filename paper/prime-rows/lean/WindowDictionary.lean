import WindowProjection
import Mathlib.Data.Nat.Sqrt

open Finset Module
namespace PrimeRows.Amplifier
noncomputable section

theorem sixth {d : ℕ} (hd : 1 ≤ d) :
    ∃ U : ℕ, 0 < U ∧ U^3 ≤ Nat.sqrt d ∧ d < (U+1)^6 := by
  let S := (Icc 1 d).filter (fun u => u^6 ≤ d)
  have hs : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hd⟩,by simpa using hd⟩⟩
  let U := S.max' hs
  have hu : U ∈ S := max'_mem _ hs
  obtain ⟨ht,h₆⟩ := mem_filter.mp hu
  refine ⟨U,(mem_Icc.mp ht).1,Nat.le_sqrt.mpr ?_,?_⟩
  · rwa [← sq,← pow_mul]
  by_contra! hc
  have hm : U+1 ∈ S := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,(Nat.le_self_pow (by decide : 6 ≠ 0) _).trans hc⟩,hc⟩
  have : U+1 ≤ U := le_max' _ _ hm
  omega

def Claim := ∀ d : ℕ, 1 ≤ d → ∀ P : Finset ℕ,
    ∃ V : Submodule ℂ (Space P), finrank ℂ V ≤ d ∧
      ∀ (Q T : Finset ℕ) (N H : ℕ), d ≤ H → T ⊆ Ioc N (N+H) →
        (∀ q ∈ Q, Nat.Prime q) →
        total P Q T ^ 2 * Real.log (2*d) ≤ 112*P.card*(H:ℝ)*
          ∑ n ∈ T, ‖V.starProjection (reflected P Q n)‖^2

theorem dictionary (S : Sharp) : Claim := by
  intro d hd P
  have h₁ : Nat.sqrt d ^ 2 ≤ d := by rw [sq];exact Nat.le_sqrt.mp le_rfl
  refine ⟨basisSet (Nat.sqrt d) P,(size _ _).trans h₁,?_⟩
  intro Q T N H hh ht hq
  obtain ⟨U,hu,hb,ht'⟩ := sixth hd
  exact bound S hu hb ht' hd (h₁.trans hh) ht P Q hq

#print axioms sixth
#print axioms dictionary
end
end PrimeRows.Amplifier
