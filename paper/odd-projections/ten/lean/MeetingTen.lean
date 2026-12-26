import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Scalar contact with a symmetric support interval, Sections 20 and 21. -/
namespace TenPoints
open Finset
open scoped Classical

/-- The two narrow layers project to zero before the vertical coefficient
    t is introduced. No central symmetry of B is assumed. -/
theorem contact (A B : Finset ℝ) (M E a : ℝ) (ha : 0 < a)
    (hA : Even A.card) (hB : Even B.card)
    (hm : M ∈ A) (hl : ∀ x ∈ A, x ≤ M)
    (he : 0 < E) (hb : -E ∈ B) (hh : ∀ y ∈ B, -E ≤ y)
    (hw : M < a * E) (hn : -(a * E) < M) :
    let t := (M+E)/(1+a)
    t ≠ 0 → (t ∈ B ↔ -t ∈ B) →
      Odd ((A.image (fun x => x - (1+a)*t)) ∪ B ∪ {-t,t}).card := by
  intro t ht hs
  have h : 0 < 1+a := add_pos zero_lt_one ha
  have hte : t < E := (div_lt_iff₀ h).mpr (by linarith)
  have het : -E < t := (lt_div_iff₀ h).mpr (by linarith)
  have eq : (1+a)*t = M+E := mul_div_cancel₀ _ h.ne'
  let C := A.image (fun x => x - (1+a)*t)
  have hc : C.card = A.card := by
    have hi : Function.Injective (fun x : ℝ => x - (1+a)*t) :=
      fun _ _ e => sub_left_inj.mp e
    exact card_image_of_injective A hi
  have hc' : ∀ x ∈ C, x ≤ -E := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    linarith [hl y hy]
  have hb' : -E ∈ C := mem_image.mpr ⟨M,hm,by linarith⟩
  have hcb : C ∩ B = {-E} := by
    ext y
    simp only [mem_inter,mem_singleton]
    exact ⟨fun h1 => le_antisymm (hc' y h1.1) (hh y h1.2),
      fun h1 => h1.symm ▸ ⟨hb',hb⟩⟩
  have count := card_union_add_card_inter C B
  rw [hcb,card_singleton,hc] at count
  have hc₁ : t ∉ C := fun h1 => by linarith [hc' t h1]
  have hc₂ : -t ∉ C := fun h1 => by linarith [hc' (-t) h1]
  obtain ⟨j,hj⟩ := hA
  obtain ⟨k,hk⟩ := hB
  change Odd (C ∪ B ∪ {-t,t}).card
  by_cases hi : t ∈ B
  · have le : ({-t,t} : Finset ℝ) ⊆ C ∪ B := by
      intro y hy
      rcases mem_insert.mp hy with h1|h1
      · exact mem_union_right _ (h1.symm ▸ hs.mp hi)
      · rw [mem_singleton] at h1
        exact mem_union_right _ (h1.symm ▸ hi)
    rw [union_eq_left.mpr le]
    exact ⟨j+k-1,by omega⟩
  · have hm' : -t ∉ B := fun h1 => hi (hs.mpr h1)
    have hd : Disjoint (C ∪ B) ({-t,t} : Finset ℝ) := by
      rw [disjoint_left]
      intro y hy hy'
      rcases mem_insert.mp hy' with h1|h1
      · exact (mem_union.mp (show -t ∈ C ∪ B by rwa [← h1])).elim hc₂ hm'
      · rw [mem_singleton] at h1
        exact (mem_union.mp (show t ∈ C ∪ B by rwa [← h1])).elim hc₁ hi
    have hnt : -t ≠ t := fun h1 => ht (by linarith)
    rw [card_union_of_disjoint hd,card_insert_of_notMem (by simp [hnt]),card_singleton]
    exact ⟨j+k,by omega⟩

end TenPoints

#print axioms TenPoints.contact
