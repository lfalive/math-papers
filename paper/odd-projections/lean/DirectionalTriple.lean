import ExtremeFrame
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

def area (x y z : Plane) :=
  (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)

theorem area_zero_of_row {E F : ℝ} (hn : E ≠ 0 ∨ F ≠ 0) {x y z : Plane}
    (hxy : rowMap E F x = rowMap E F y)
    (hxz : rowMap E F x = rowMap E F z) : area x y z = 0 := by
  unfold rowMap at hxy hxz
  unfold area
  rcases hn with h|h
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    linear_combination (x.2-z.2)*hxy + (y.2-x.2)*hxz
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    linear_combination (z.1-x.1)*hxy + (x.1-y.1)*hxz

theorem stack_constant_base (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : K.Nonempty) (A B l : ℝ) (hne : A ≠ 0 ∨ B ≠ 0)
    (hc : ∀ p ∈ P, rowMap A B p = l) : StackOdd P K := by
  classical
  let u : P3 := !₂[A,B,0]
  have h : u ≠ 0 := by
    intro h
    have ha := congrArg (fun z : P3 => z 0) h
    have hb := congrArg (fun z : P3 => z 1) h
    simp [u] at ha hb
    exact hne.elim (· ha) (· hb)
  have hu (z : StackPoint) (hz : z ∈ P.product K) :
      inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u = l := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hh := hc _ (mem_product.mp hz).1
    simpa [u,dotProduct,Fin.sum_univ_three,rowMap,mul_comm] using hh
  refine ⟨u,h,?_⟩
  rw [image_image]
  have him : ((P.product K).image fun z =>
      inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u) = {l} := by
    ext w
    constructor
    · intro hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      exact mem_singleton.mpr (hu z hz)
    · intro hw
      obtain ⟨z,hz⟩ := hp.product hk
      exact mem_image.mpr ⟨z,hz,(hu z hz).trans (mem_singleton.mp hw).symm⟩
  simp only [Function.comp_def,him,card_singleton]
  decide

/-- If the stack has no odd projection, every nonzero linear coordinate
of the base sees a collinear triple, at a scale fixed by its full width
and the least odd-multiplicity height gap. No assumption on support ties. -/
theorem forced_directional_triple (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : K.Nonempty) (hno : ¬StackOdd P K)
    (A B l h b : ℝ) (hne : A ≠ 0 ∨ B ≠ 0)
    (hl : ∃ p ∈ P, rowMap A B p = l) (hh : ∃ q ∈ P, rowMap A B q = h)
    (hbox : ∀ p ∈ P, l ≤ rowMap A B p ∧ rowMap A B p ≤ h)
    (hb : VGap K b) (hmin : ∀ y, VGap K y → b ≤ y) :
    l < h ∧ ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
      area x y z = 0 ∧ ∃ i ∈ K, ∃ j ∈ K, ∃ k ∈ K,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      rowMap A B y - rowMap A B x = (h-l)/b*(i-j) ∧
      rowMap A B z - rowMap A B x = (h-l)/b*(i-k) ∧ 0 < b := by
  classical
  have hlt : l < h := by
    by_contra! ho
    apply hno
    apply stack_constant_base P K hp hk A B l hne
    intro p hm
    linarith [(hbox p hm).1,(hbox p hm).2]
  obtain ⟨E,F,he,ha,hmax⟩ := aligned_frame P A B (-B) A l h hlt hl hh hbox
  have hdet : E ≠ 0 ∨ F ≠ 0 := by
    by_contra! H
    rw [H.1,H.2] at he
    rcases hne with h|h <;> nlinarith only [he,sq_nonneg A,sq_nonneg B,sq_pos_of_ne_zero h]
  have hb' := (extremal_matches _ _ _ _ ha hb hmax hmin).2.1
  obtain ⟨s,t,H⟩ := stack_forces_pattern P K hp hno A B E F _ _ ha hb hmax hmin
  obtain ⟨i,hi,j,hj,k,hk',hij,hik,hjk⟩ := two_lt_card.mp H
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  obtain ⟨hk',h3⟩ := mem_filter.mp hk'
  obtain ⟨x,hx,ex⟩ := mem_image.mp h1
  obtain ⟨y,hy,ey⟩ := mem_image.mp h2
  obtain ⟨z,hz,ez⟩ := mem_image.mp h3
  have ex' : rowMap A B x = s-(h-l)/b*i := congrArg Prod.fst ex
  have ey' : rowMap A B y = s-(h-l)/b*j := congrArg Prod.fst ey
  have ez' : rowMap A B z = s-(h-l)/b*k := congrArg Prod.fst ez
  have ex'' : rowMap E F x = t := congrArg Prod.snd ex
  have ey'' : rowMap E F y = t := congrArg Prod.snd ey
  have ez'' : rowMap E F z = t := congrArg Prod.snd ez
  exact ⟨hlt,x,hx,y,hy,z,hz,area_zero_of_row hdet
    (ex''.trans ey''.symm) (ex''.trans ez''.symm),i,hi,j,hj,k,hk',hij,hik,hjk,
    by rw [ex',ey'];ring,by rw [ex',ez'];ring,hb'⟩

#print axioms area_zero_of_row
#print axioms stack_constant_base
#print axioms forced_directional_triple
end
end OddProjectionResearch
