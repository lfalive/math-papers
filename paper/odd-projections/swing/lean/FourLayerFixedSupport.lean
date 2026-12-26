import FourLayerFirstTouch
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- The adjacent support ratios of four arbitrary nonempty horizontal
layers. Over any connected continuous family of planar directions, absence
of an odd projection forces a fixed pair of identical maximal ratios. -/
theorem four_layer_fixed_support_obstruction
    {X:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty) (h:ℕ→ℝ)
    (α β:X→ℝ) (ha:Continuous α) (hb:Continuous β)
    (hdir:∀ x,α x≠0 ∨ β x≠0) (hheight:∀ i<3,h i<h (i+1))
    (hno:¬∃ u:P3,u≠0 ∧ Odd (((range 4).biUnion (fun i=>(P i).image (fun y:ℝ×ℝ=>(!₂[y.1,y.2,h i]:P3)))).image (fun p=>inner ℝ p u)).card) :
    let F:=fun (i:ℕ) (x:X)=>(P i).sup' (hp i) (fun y=>α x*y.1+β x*y.2)
    let E:=fun (i:ℕ) (x:X)=>(P i).inf' (hp i) (fun y=>α x*y.1+β x*y.2)
    let R:=fun i x=>(F i x-E (i+1) x)/(h (i+1)-h i)
    (∀ x,R 0 x=R 1 x ∧ R 2 x<R 0 x) ∨
    (∀ x,R 0 x=R 2 x ∧ R 1 x<R 0 x) ∨
    (∀ x,R 1 x=R 2 x ∧ R 0 x<R 1 x) := by
  classical
  dsimp only
  let f:=fun (i:ℕ) (x:X)=>(P i).sup' (hp i) (fun y=>α x*y.1+β x*y.2)
  let e:=fun (i:ℕ) (x:X)=>(P i).inf' (hp i) (fun y=>α x*y.1+β x*y.2)
  let R:=fun i x=>(f i x-e (i+1) x)/(h (i+1)-h i)
  have Hf (i:ℕ):Continuous (f i):=Continuous.finset_sup'_apply (hp i)
    (fun y _=>(ha.mul continuous_const).add (hb.mul continuous_const))
  have He (i:ℕ):Continuous (e i):=Continuous.finset_inf'_apply (hp i)
    (fun y _=>(ha.mul continuous_const).add (hb.mul continuous_const))
  have HR (i:ℕ):Continuous (R i):=(Hf i).sub (He (i+1)) |>.div_const _
  apply fixed_double_max_pair (R 0) (R 1) (R 2) (HR 0) (HR 1) (HR 2)
  intro x
  have hl (i:ℕ):e i x∈(P i).image (fun y:ℝ×ℝ=>α x*y.1+β x*y.2):=by
    obtain ⟨y,hy,he⟩:=Finset.exists_mem_eq_inf' (hp i) (fun y=>α x*y.1+β x*y.2)
    exact mem_image.mpr ⟨y,hy,he.symm⟩
  have hu (i:ℕ):f i x∈(P i).image (fun y:ℝ×ℝ=>α x*y.1+β x*y.2):=by
    obtain ⟨y,hy,he⟩:=Finset.exists_mem_eq_sup' (hp i) (fun y=>α x*y.1+β x*y.2)
    exact mem_image.mpr ⟨y,hy,he.symm⟩
  have hbound (i:ℕ) (a:ℝ) (ha:a∈(P i).image (fun y:ℝ×ℝ=>α x*y.1+β x*y.2)):
      e i x≤a ∧ a≤f i x:=by
    obtain ⟨y,hy,rfl⟩:=mem_image.mp ha
    exact ⟨Finset.inf'_le _ hy,Finset.le_sup' (fun y:ℝ×ℝ=>α x*y.1+β x*y.2) hy⟩
  exact four_layer_first_touch_obstruction P h (fun i=>e i x) (fun i=>f i x) (α x) (β x) (hdir x) hl hu hbound hheight hno

#print axioms four_layer_fixed_support_obstruction
end
end OddProjectionResearch
