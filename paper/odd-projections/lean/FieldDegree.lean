import OneLayer
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

variable {X : Submodule F ℝ} [FiniteDimensional F X]

def Stable (X : Submodule F ℝ) (c : ℝ) := ∀ x ∈ X, c*x ∈ X

lemma stable_of_le {t : ℝ} (h : X ≤ X.map (LinearMap.mulLeft F t)) : Stable X t := by
  have e := Submodule.eq_of_le_of_finrank_le h (Submodule.finrank_map_le _ _)
  intro x hx
  exact e.ge (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

lemma stable_inv {t : ℝ} (h : Stable X t) : Stable X t⁻¹ := by
  by_cases ht : t = 0
  · intro x _
    simp [ht]
  let L : X →ₗ[F] X := (LinearMap.mulLeft F t).restrict (fun x hx => h x hx)
  have hinj : Function.Injective L := by
    intro a b he
    exact Subtype.ext (mul_left_cancel₀ ht (congrArg Subtype.val he))
  intro x hx
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hinj (⟨x,hx⟩ : X)
  have he : t*a.val=x := congrArg Subtype.val ha
  rw [← he,inv_mul_cancel_left₀ ht]
  exact a.property

lemma stable_adjoin {T : Set ℝ} (h : ∀ t ∈ T, Stable X t) (c : ℝ)
    (hc : c ∈ IntermediateField.adjoin F T) : Stable X c := by
  induction hc using IntermediateField.adjoin_induction F with
  | mem x hx => exact h x hx
  | algebraMap a =>
    intro x hx
    rw [←Algebra.smul_def];exact X.smul_mem _ hx
  | add a b _ _ ha hb =>
    intro x hx
    rw [add_mul];exact X.add_mem (ha _ hx) (hb _ hx)
  | inv a _ ha => exact stable_inv ha
  | mul a b _ _ ha hb =>
    intro x hx
    rw [mul_assoc];exact ha _ (hb _ hx)

theorem degree_divides {T : Set ℝ} (h : ∀ t ∈ T, Stable X t) :
    finrank F (IntermediateField.adjoin F T) ∣ finrank F X := by
  let E := IntermediateField.adjoin F T
  let Y : Submodule E ℝ :=
    { X.toAddSubmonoid with
      smul_mem' := fun (a : E) _ hx => stable_adjoin h a a.property _ hx }
  have he : Y.restrictScalars F = X := rfl
  rw [←he]
  exact ⟨finrank E Y,(finrank_mul_finrank F E Y).symm⟩

theorem single_degree {t : ℝ} (h : Stable X t) :
    (minpoly F t).natDegree ∣ finrank F X := by
  by_cases h0 : X=⊥
  · subst X;rw [finrank_bot];exact dvd_zero _
  have h' := degree_divides (X:=X) (T:={t}) (by simpa)
  have ht : IsIntegral F t := by
    by_contra he
    have ht : Transcendental F t := fun ha => he ha.isIntegral
    obtain ⟨d,hd,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hh := of_transcendental ht (finrank F X+1)
    have hne : t ≠ 0 := fun e => ht (e.symm ▸ isAlgebraic_zero)
    apply escape hd hn hh (Nat.lt_succ_self _)
    intro x hx
    exact Submodule.mem_map.mpr ⟨t⁻¹*x,stable_inv h _ hx,mul_inv_cancel_left₀ hne x⟩
  rw [← IntermediateField.adjoin.finrank ht]
  exact h'

#print axioms stable_adjoin
#print axioms degree_divides
#print axioms single_degree
end
end StackPencil
