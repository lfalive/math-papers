import Pool389
import Mathlib.Analysis.Convex.Birkhoff

/-! Completing a substochastic matrix by diagonal slack and a transposed copy. -/
open Finset Matrix
namespace WoW389.Lottery
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

def complete (A : X → X → ℝ) : X ⊕ X → X ⊕ X → ℝ
| .inl x, .inl y => A x y
| .inl x, .inr y => if y=x then 1-row A x else 0
| .inr x, .inl y => if x=y then 1-col A y else 0
| .inr x, .inr y => A y x

theorem complete_ds {A : X → X → ℝ} (ha : Small A) :
    Matrix.of (complete A) ∈ doublyStochastic ℝ (X ⊕ X) := by
  have h : ∃ D ∈ doublyStochastic ℝ (X ⊕ X), Matrix.of (complete A) = (1:ℝ) • D := by
    rw [exists_mem_doublyStochastic_eq_smul_iff zero_le_one]
    refine ⟨?_,?_,?_⟩
    · rintro (x|x) (y|y)
      · exact ha.nn _ _
      · simp [complete]; split <;> simp [ha.rows]
      · simp [complete]; split <;> simp [ha.cols]
      · exact ha.nn _ _
    · rintro (x|x) <;> rw [Fintype.sum_sum_type] <;> simp [complete,row,col]
    · rintro (x|x) <;> rw [Fintype.sum_sum_type] <;> simp [complete,row,col]
  obtain ⟨D,hd,h⟩ := h
  simpa [h] using hd

theorem ds_pool {A : X → X → ℝ} (ha : Matrix.of A ∈ doublyStochastic ℝ X) :
    ∃ P : Pool (Equiv.Perm X), ∃ K : Equiv.Perm X → X → X → ℝ,
      (∀ i, (∀ x y, K i x y = 0 ∨ K i x y = 1) ∧
        (∀ x, row (K i) x = 1) ∧ (∀ y, col (K i) y = 1)) ∧
      ∀ x y, P.av (fun i => K i x y) = A x y := by
  obtain ⟨w,h0,h1,h2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic ha
  let s := univ.filter fun i => 0 < w i
  have hm : ∀ f : Equiv.Perm X → ℝ, ∑ i ∈ s, w i * f i = ∑ i, w i * f i := by
    intro f
    refine sum_subset (subset_univ _) ?_
    intro i hi hn
    have hz : w i = 0 := le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)) (h0 i)
    rw [hz,zero_mul]
  have hs : ∑ i ∈ s, w i = 1 := by simpa [h1] using hm (fun _ => 1)
  let P : Pool (Equiv.Perm X) := ⟨s,w,fun _ hi => (mem_filter.mp hi).2,hs⟩
  refine ⟨P,fun i => i.permMatrix ℝ,?_,?_⟩
  · intro i
    have hd : i.permMatrix ℝ ∈ doublyStochastic ℝ X := permMatrix_mem_doublyStochastic
    refine ⟨?_,sum_row_of_mem_doublyStochastic hd,sum_col_of_mem_doublyStochastic hd⟩
    intro x y
    simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]; tauto
  · intro x y
    have h := congrArg (fun D => D x y) h2
    rw [Pool.av]
    apply (hm _).trans
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply] using h

theorem rounding : Rounding := by
  intro V _ _ A ha
  obtain ⟨P,K,hk,hw⟩ := ds_pool (complete_ds ha)
  let B := fun i x y => K i (.inl x) (.inl y)
  refine ⟨_,P,B,?_,fun x y => hw (.inl x) (.inl y)⟩
  have hn : ∀ i x y, 0 ≤ K i x y := by
    intro i x y
    rcases (hk i).1 x y with e|e <;> simp [e]
  intro i hi
  have hz : ∀ x y, complete A x y = 0 → K i x y = 0 :=
    fun x y h => P.zero (fun j => hn j x y) ((hw x y).trans h) hi
  have hr := (hk i).2.1
  have hc := (hk i).2.2
  refine ⟨⟨fun _ _ => hn _ _ _,?_,?_⟩,fun _ _ => (hk i).1 _ _,
    fun _ _ h => hz _ _ h,?_,?_⟩
  · intro x
    have h := hr (.inl x)
    rw [row,Fintype.sum_sum_type] at h
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _ _ _)) h.le
  · intro y
    have h := hc (.inl y)
    rw [col,Fintype.sum_sum_type] at h
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _ _ _)) h.le
  · intro x hx
    have h := hr (.inl x)
    rw [row,Fintype.sum_sum_type,sum_eq_zero (s := univ)
      (f := fun y => K i (.inl x) (.inr y)) (fun y _ => hz _ _ (by simp [complete,hx])),add_zero] at h
    exact h
  · intro y hy
    have h := hc (.inl y)
    rw [col,Fintype.sum_sum_type,sum_eq_zero (s := univ)
      (f := fun x => K i (.inr x) (.inl y)) (fun x _ => hz _ _ (by simp [complete,hy])),add_zero] at h
    exact h

#print axioms rounding
end
end WoW389.Lottery
