import GapRatioParity
namespace OddProjectionResearch
open Finset
noncomputable section

/-- Exact count when displacements and height gaps are matched by a ratio.
No distinct-spacing assumption on either set. -/
theorem gap_pair_count {α β : Type*} [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β)
    (g : α→ℝ) (h : β→ℝ) (r : ℝ) :
    ((X.product Y).filter (fun z=>g z.1=r*h z.2)).card =
      ∑ v∈(X.image g).product (Y.image h),if v.1=r*v.2 then
        (X.filter (fun x=>g x=v.1)).card*(Y.filter (fun y=>h y=v.2)).card else 0 := by
  classical
  let C:=(X.product Y).filter (fun z=>g z.1=r*h z.2)
  let T:=(X.image g).product (Y.image h)
  let f (z:α×β):ℝ×ℝ:=(g z.1,h z.2)
  have hs : C.card=∑ v∈T,(C.filter (fun z=>f z=v)).card := by
    apply card_eq_sum_card_fiberwise
    intro z hz
    have H:=mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨mem_image.mpr ⟨z.1,H.1,rfl⟩,mem_image.mpr ⟨z.2,H.2,rfl⟩⟩
  rw [hs]
  apply sum_congr rfl
  intro v _
  by_cases hv:v.1=r*v.2
  · rw [ite_eq_left hv]
    have H : C.filter (fun z=>f z=v)=(X.filter (fun x=>g x=v.1)).product (Y.filter (fun y=>h y=v.2)) := by
      ext ⟨x,y⟩
      constructor
      · intro hz
        have H1:=mem_filter.mp hz
        have H2:=mem_product.mp (mem_filter.mp H1.1).1
        exact mem_product.mpr ⟨mem_filter.mpr ⟨H2.1,congrArg Prod.fst H1.2⟩,mem_filter.mpr ⟨H2.2,congrArg Prod.snd H1.2⟩⟩
      · intro hz
        have H1:=mem_product.mp hz
        have Hx:=mem_filter.mp H1.1
        have Hy:=mem_filter.mp H1.2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Hx.1,Hy.1⟩,?_⟩,Prod.ext Hx.2 Hy.2⟩
        change g x=r*h y
        rw [Hx.2,Hy.2,hv]
    rw [H]; exact card_product _ _
  · rw [ite_eq_right hv]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have H:=mem_filter.mp hz
    have He: g z.1=r*h z.2:=(mem_filter.mp H.1).2
    exact hv (by rw [←congrArg Prod.fst H.2,←congrArg Prod.snd H.2];exact He)

#print axioms gap_pair_count
end
end OddProjectionResearch
