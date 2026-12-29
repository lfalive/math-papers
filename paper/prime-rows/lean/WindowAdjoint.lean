import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace PrimeRows.Tiles
open Finset Module
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- A single left test space controls the sum of the captures in all column
blocks. It may have smaller dimension if the original test has a kernel. -/
theorem exchange {ι : Type} [Fintype ι] (T : E →ₗ[ℂ] F) {v : ι → E} (h : Orthonormal ℂ v) :
    ∃ k ≤ Fintype.card ι, ∃ u : Fin k → F, Orthonormal ℂ u ∧
    ∑ i, ‖T (v i)‖^2 ≤ ∑ j, ‖LinearMap.adjoint T (u j)‖^2 := by
  classical
  let W := Submodule.span ℂ (Set.range (T ∘ v))
  let w (i : ι) : W := ⟨T (v i),Submodule.subset_span (Set.mem_range_self i)⟩
  let b := stdOrthonormalBasis ℂ W
  let u (j : Fin (finrank ℂ W)) : F := b j
  have hU : Orthonormal ℂ u :=
    ⟨fun i => b.orthonormal.1 i,fun i j hij => b.orthonormal.2 hij⟩
  refine ⟨finrank ℂ W,finrank_range_le_card (R:=ℂ) (T ∘ v),u,hU,?_⟩
  have he (i : ι) : ‖T (v i)‖^2 = ∑ j, ‖⟪v i,LinearMap.adjoint T (u j)⟫_ℂ‖^2 := by
    simp_rw [LinearMap.adjoint_inner_right]
    exact (b.sum_sq_norm_inner_left (w i)).symm
  simp_rw [he]
  rw [sum_comm]
  exact sum_le_sum fun j _ => h.sum_inner_products_le (LinearMap.adjoint T (u j))

#print axioms exchange
end PrimeRows.Tiles
