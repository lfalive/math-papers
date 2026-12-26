import PencilSpace
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

variable {A : Finset ℝ} {t : ℝ}

/-- A homomorphism that separates A and kills all t-scaled
differences in its linear span. -/
theorem separator (ha : 1 < A.card) {o : ℝ} (_ho : o ∈ A)
    {n : ℕ} (hi : Enough F t n) (hn : finrank F (space F A o) < n) :
    ∃ f : ℝ →+ ℝ, (∃ x ∈ A, f x ≠ f o) ∧
      ∀ d ∈ (space F A o).map (LinearMap.mulLeft F t), f d = 0 := by
  let X := space F A o
  let Y := X.map (LinearMap.mulLeft F t)
  obtain ⟨v,hv,hne⟩ := exists_mem_ne ha o
  have hx : ¬ X ≤ Y := escape (mem_space F hv o) (sub_ne_zero.mpr hne) hi hn
  have hv' : ∃ x ∈ A, x-o ∉ Y := by
    by_contra! h
    apply hx
    apply Submodule.span_le.mpr
    intro x hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    exact h u (mem_erase.mp hu).2
  obtain ⟨x,hx,hout⟩ := hv'
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hout
  let f := (algebraMap F ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  refine ⟨f,⟨x,hx,?_⟩,?_⟩
  · intro he
    have he' : φ x=φ o := (algebraMap F ℝ).injective he
    exact hφ (by rw [map_sub,he',sub_self])
  intro d hd
  change algebraMap F ℝ (φ d) = 0
  rw [show φ d = 0 from hker hd,map_zero]

/-- Break ties in the order given by the additive functional using
the original real order. The resulting displacement occurs once. -/
theorem extreme (f : ℝ →+ ℝ) {o : ℝ} (ho : o ∈ A) (hne : ∃ x ∈ A, f x ≠ f o) :
    ∃ a ∈ A, ∃ b ∈ A, f a < f b ∧
      ∀ x ∈ A, ∀ y ∈ A, y-x = b-a → x=a ∧ y=b := by
  obtain ⟨u,hu,hlo⟩ := exists_min_image A f ⟨_,ho⟩
  obtain ⟨v,hv,hhi⟩ := exists_max_image A f ⟨_,ho⟩
  let L := A.filter (fun x => f x=f u)
  let R := A.filter (fun x => f x=f v)
  have hl : L.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  have hr : R.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  let a := L.min' hl
  let b := R.max' hr
  obtain ⟨ha,he⟩ : a ∈ A ∧ f a=f u := mem_filter.mp (min'_mem L hl)
  obtain ⟨hb,hg⟩ : b ∈ A ∧ f b=f v := mem_filter.mp (max'_mem R hr)
  refine ⟨a,ha,b,hb,?_,?_⟩
  · obtain ⟨x,hx,hne'⟩ := hne
    have := hlo x hx
    have := hhi x hx
    have := hlo o ho
    have := hhi o ho
    rcases lt_or_gt_of_ne hne' with h|h <;> linarith
  intro x hx y hy heq
  have h1 := hlo x hx
  have h2 := hhi y hy
  have ht := congrArg f heq
  rw [map_sub,map_sub] at ht
  have hx' : a ≤ x := min'_le L x (mem_filter.mpr ⟨hx,by linarith⟩)
  have hy' : y ≤ b := le_max' R y (mem_filter.mpr ⟨hy,by linarith⟩)
  constructor <;> linarith

theorem rare_difference (ha : 1 < A.card) {o : ℝ} (ho : o ∈ A)
    {n : ℕ} (hi : Enough F t n) (hn : finrank F (space F A o) < n) :
    ∃ a ∈ A, ∃ b ∈ A, b-a ∉ (space F A o).map (LinearMap.mulLeft F t) ∧
      ∀ x ∈ A, ∀ y ∈ A, y-x = b-a → x=a ∧ y=b := by
  obtain ⟨f,hf,hz⟩ := separator ha ho hi hn
  obtain ⟨a,ha,b,hb,hl,he⟩ := extreme f ho hf
  refine ⟨a,ha,b,hb,?_,he⟩
  intro h
  have ht := hz (b-a) h
  rw [map_sub] at ht
  linarith

#print axioms separator
#print axioms extreme
#print axioms rare_difference
end
end StackPencil
