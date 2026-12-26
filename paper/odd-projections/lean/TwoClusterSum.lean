import SomeNearGapStack
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- Two congruent height clusters separated by more than their internal
width admit a scaling giving an odd sumset with any finite real seed
having at least two points. -/
theorem odd_two_cluster_sum (A H:Finset ℝ) (hA:2≤A.card) (hH:H.Nonempty)
    (t:ℝ) (ht:H.max' hH-H.min' hH<t) :
    ∃ r:ℝ,0<r ∧ Odd (((A.product (H∪H.image (fun x=>x+t))).image (fun z=>z.1+r*z.2)).card) := by
  classical
  have ha:A.Nonempty:=card_pos.mp (by omega)
  let a0:=A.min' ha
  let a1:=A.max' ha
  let h0:=H.min' hH
  let h1:=H.max' hH
  have ha0:a0∈A:=min'_mem A ha
  have ha1:a1∈A:=max'_mem A ha
  have hh0:h0∈H:=min'_mem H hH
  have hh1:h1∈H:=max'_mem H hH
  have hW:0<a1-a0:=by
    by_contra! H'
    have hsub:A⊆{a0}:=by
      intro x hx
      have H1:=min'_le A x hx
      have H2:=le_max' A x hx
      exact mem_singleton.mpr (by linarith)
    have hC:=card_le_card hsub
    rw [card_singleton] at hC;omega
  let r:=(a1-a0)/(t-(h1-h0))
  have hd:0<t-(h1-h0):=sub_pos.mpr ht
  have hr:0<r:=div_pos hW hd
  have hrw:r*(t-(h1-h0))=a1-a0:=div_mul_cancel₀ _ (ne_of_gt hd)
  let B:=(A.product H).image (fun z=>z.1+r*z.2)
  have hb:B.Nonempty:=⟨a0+r*h0,mem_image.mpr ⟨(a0,h0),mem_product.mpr ⟨ha0,hh0⟩,rfl⟩⟩
  have hmin:B.min' hb=a0+r*h0:=by
    have hm:a0+r*h0∈B:=mem_image.mpr ⟨(a0,h0),mem_product.mpr ⟨ha0,hh0⟩,rfl⟩
    apply le_antisymm (min'_le B _ hm)
    apply le_min'
    intro x hx
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    have H1:=mem_product.mp hz
    have L1:=min'_le A z.1 H1.1
    have L2:=mul_le_mul_of_nonneg_left (min'_le H z.2 H1.2) hr.le
    dsimp [a0,h0] at *;linarith
  have hmax:B.max' hb=a1+r*h1:=by
    have hm:a1+r*h1∈B:=mem_image.mpr ⟨(a1,h1),mem_product.mpr ⟨ha1,hh1⟩,rfl⟩
    apply le_antisymm _ (le_max' B _ hm)
    apply max'_le
    intro x hx
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    have H1:=mem_product.mp hz
    have L1:=le_max' A z.1 H1.1
    have L2:=mul_le_mul_of_nonneg_left (le_max' H z.2 H1.2) hr.le
    dsimp [a1,h1] at *;linarith
  have hw:B.max' hb-B.min' hb=r*t:=by rw [hmax,hmin];nlinarith only [hrw]
  have heq:(A.product (H∪H.image (fun x=>x+t))).image (fun z=>z.1+r*z.2)=B∪B.image (fun x=>x+r*t):=by
    ext x;constructor
    · intro hx
      obtain ⟨⟨a,h⟩,hz,rfl⟩:=mem_image.mp hx
      have HZ:=mem_product.mp hz
      rcases mem_union.mp HZ.2 with hH'|hH'
      · exact mem_union_left _ (mem_image.mpr ⟨(a,h),mem_product.mpr ⟨HZ.1,hH'⟩,rfl⟩)
      · obtain ⟨h',hh',rfl⟩:=mem_image.mp hH'
        apply mem_union_right
        exact mem_image.mpr ⟨a+r*h',mem_image.mpr ⟨(a,h'),mem_product.mpr ⟨HZ.1,hh'⟩,rfl⟩,by ring⟩
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨⟨a,h⟩,hz,rfl⟩:=mem_image.mp hx
        have HZ:=mem_product.mp hz
        exact mem_image.mpr ⟨(a,h),mem_product.mpr ⟨HZ.1,mem_union_left _ HZ.2⟩,rfl⟩
      · obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
        obtain ⟨⟨a,h⟩,hz,rfl⟩:=mem_image.mp hy
        have HZ:=mem_product.mp hz
        exact mem_image.mpr ⟨(a,h+t),mem_product.mpr ⟨HZ.1,mem_union_right _ (mem_image.mpr ⟨h,HZ.2,rfl⟩)⟩,by ring⟩
  refine ⟨r,hr,?_⟩
  rw [heq,←hw]
  exact oddWidthUnion B hb

#print axioms odd_two_cluster_sum
end
end OddProjectionResearch
