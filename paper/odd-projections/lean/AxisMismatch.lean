import AxisBoundary
namespace OddProjectionResearch
open Finset
noncomputable section

theorem mismatch_support {P : Finset Plane} {z : Plane} (h : mismatch P z) :
    supported P z := h.imp (fun h => h.1) (fun h => h.1)

theorem mismatch_below {P : Finset Plane} (ht : AxisTriples P) (hd : Diamond P)
    {z : Plane} (h : mismatch P z) : z.1+z.2 < 1 := by
  refine lt_of_le_of_ne (supported_bounds hd (mismatch_support h)).1.2 ?_
  intro e
  have hn {a : Plane} (ha : a ∈ P) (ha' : -a ∈ P) : ¬mismatch P a := by
    rintro (h|h)
    · exact h.2 ha'
    · exact h.2 (by simpa using ha)
  rcases supported_boundary ht hd (mismatch_support h) e with rfl|rfl
  · exact hn hd.east (by simpa using hd.west) h
  · exact hn hd.north (by simpa using hd.south) h

/-- The extremal mismatch cannot be exposed even when its diagonal
level has ties. The east endpoint breaks ties by first coordinate;
on the horizontal axis we use the north endpoint instead. -/
theorem no_positive_mismatch {P : Finset Plane} (ht : AxisTriples P)
    (he : AxisEven P) (hd : Diamond P) {z : Plane} (hz : mismatch P z)
    (hp : 0 < z.1+z.2) : False := by
  classical
  let m (p : Plane) := p.1+p.2
  let T := (P ∪ P.image Neg.neg).filter (mismatch P)
  have mem (p : Plane) : p ∈ T ↔ mismatch P p := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    rcases mismatch_support h with hx|hx
    · exact mem_union_left _ hx
    exact mem_union_right _ (mem_image.mpr ⟨-p,hx,neg_neg p⟩)
  obtain ⟨w,hw,hw'⟩ := exists_max_image T m ⟨z,(mem z).mpr hz⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image (T.filter fun p => m p=m w) Prod.fst
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨hb0,hbe⟩ := mem_filter.mp hb
  have hb1 := (mem b).mp hb0
  have hmax (v : Plane) (hv : mismatch P v) : m v ≤ m b := by
    rw [hbe]
    exact hw' v ((mem v).mpr hv)
  have hpos : 0 < b.1+b.2 := hp.trans_le (hmax z hz)
  have htop := mismatch_below ht hd hb1
  have hdif := (supported_bounds hd (mismatch_support hb1)).2
  have face (u v : Plane) (hu : supported P u) (hv : mismatch P v)
      (heq : u.1+v.1+u.2+v.2=1+(b.1+b.2)) :
      (u=(1,0) ∨ u=(0,1)) ∧ v.1 ≤ b.1 := by
    have hv' : v.1+v.2 ≤ b.1+b.2 := hmax v hv
    have he' : u.1+u.2=1 := by
      linarith only [hv',heq,(supported_bounds hd hu).1.2]
    refine ⟨supported_boundary ht hd hu he',hb' v (mem_filter.mpr ⟨(mem v).mpr hv,?_⟩)⟩
    rw [←hbe]
    dsimp [m]
    linarith only [heq,he']
  by_cases hy : b.2 = 0
  · apply exclude_mismatch ht he hd.north (by simpa using hd.south) hb1
    · change (0:ℝ) ≠ b.1;linarith
    · change (1:ℝ) ≠ b.2;linarith
    · change (0:ℝ)+b.1 ≠ 0;linarith
    · change (1:ℝ)+b.2 ≠ 0;linarith
    intro u v hu hv e1 e2
    change u.1+v.1=0+b.1 at e1
    change u.2+v.2=1+b.2 at e2
    obtain ⟨hf,_⟩ := face u v hu hv (by linarith)
    rcases hf with rfl|rfl
    · have hvd := (supported_bounds hd (mismatch_support hv)).2
      dsimp at e1 e2
      exfalso;linarith
    · exact ⟨rfl,Prod.ext (add_left_cancel e1) (add_left_cancel e2)⟩
  · apply exclude_mismatch ht he hd.east (by simpa using hd.west) hb1
    · change (1:ℝ) ≠ b.1;linarith
    · exact Ne.symm hy
    · change (1:ℝ)+b.1 ≠ 0;linarith
    · simpa using hy
    intro u v hu hv e1 e2
    change u.1+v.1=1+b.1 at e1
    change u.2+v.2=0+b.2 at e2
    obtain ⟨hf,hv1⟩ := face u v hu hv (by linarith)
    rcases hf with rfl|rfl
    · exact ⟨rfl,Prod.ext (add_left_cancel e1) (add_left_cancel e2)⟩
    · dsimp at e1;exfalso;linarith

#print axioms no_positive_mismatch
end
end OddProjectionResearch
