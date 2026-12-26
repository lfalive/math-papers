import AxisMismatch
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem stack_of_base_levels (P : Finset Plane) (K : Finset ℝ)
    (hk : K.Nonempty) (A B : ℝ) (hne : A ≠ 0 ∨ B ≠ 0)
    (ho : Odd (P.image (rowMap A B)).card) : StackOdd P K := by
  classical
  let u : P3 := !₂[A,B,0]
  have h : u ≠ 0 := by
    intro h
    have ha := congrArg (fun z : P3 => z 0) h
    have hb := congrArg (fun z : P3 => z 1) h
    simp [u] at ha hb
    exact hne.elim (· ha) (· hb)
  have hp : (P.product K).image Prod.fst = P := by
    ext p
    simp
    exact fun _ => hk
  have hu (z : StackPoint) :
      inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u = rowMap A B z.1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,dotProduct,Fin.sum_univ_three,rowMap,mul_comm]
  refine ⟨u,h,?_⟩
  rw [image_image]
  have h : Odd (((P.product K).image Prod.fst).image (rowMap A B)).card := by
    rw [hp]; exact ho
  rw [image_image] at h
  simp only [Function.comp_def]
  rw [show (fun z : StackPoint => inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u) =
    (fun z => rowMap A B z.1) from funext hu]
  exact h

/-- It suffices to pair the points with nonzero diagonal levels.
If zero is absent, full symmetry follows and the north pole has
zero first coordinate. -/
theorem stack_unit_box {P : Finset Plane} (hb : UnitBox P) (ht : AxisTriples P)
    (K : Finset ℝ) (hk : 2 ≤ K.card) : StackOdd P K := by
  classical
  obtain ⟨e,he,_⟩ := hb.east
  have hk' : K.Nonempty := card_pos.mp (by omega)
  by_contra hno
  have ha := axis_even_of_no_stack P K ⟨e,he⟩ hk ht hno
  have hd := axis_diamond hb ha
  have pair (z : Plane) (hz : z ∈ P) (hne : z.1+z.2 ≠ 0) : -z ∈ P := by
    by_contra hn
    have H : mismatch P z := .inl ⟨hz,hn⟩
    rcases lt_or_gt_of_ne hne with h|h
    · exact no_positive_mismatch ht ha hd (mismatch_neg H)
        (by simp only [Prod.fst_neg,Prod.snd_neg];linarith)
    · exact no_positive_mismatch ht ha hd H h
  apply hno
  by_cases hz : 0 ∈ P.image (rowMap 1 1)
  · apply stack_of_base_levels P K hk' 1 1 (.inl one_ne_zero)
    apply oddSymmetricLevels _ hz
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    by_cases heq : p.1+p.2 = 0
    · simpa [rowMap,heq] using hz
    exact mem_image.mpr ⟨-p,pair p hp heq,by simp [rowMap,add_comm]⟩
  · apply stack_of_base_levels P K hk' 1 0 (.inl one_ne_zero)
    apply oddSymmetricLevels _ (mem_image.mpr ⟨_,hd.north,by simp [rowMap]⟩)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hn : p.1+p.2 ≠ 0 := fun hh => hz (mem_image.mpr ⟨p,hp,by simp [rowMap,hh]⟩)
    exact mem_image.mpr ⟨-p,pair p hp hn,by simp [rowMap]⟩

#print axioms stack_of_base_levels
#print axioms stack_unit_box
end
end OddProjectionResearch
