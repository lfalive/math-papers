import ShearFour
import SomeNearGapStack

namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

def StackOdd (P : Finset Plane) (K : Finset ℝ) : Prop :=
  let S := (P.product K).image fun z => (!₂[z.1.1,z.1.2,z.2] : P3)
  ∃ u : P3, u ≠ 0 ∧ Odd (S.image fun p => inner ℝ p u).card

def baseChange (P : Finset Plane) (A B C D : ℝ) : Finset Plane :=
  P.image fun p => (A*p.1+B*p.2, C*p.1+D*p.2)

/-- A linear planar change before the shear may be singular. -/
theorem stack_of_shear (P : Finset Plane) (K : Finset ℝ)
    (A B C D r : ℝ) (hr : 0 < r)
    (ho : Odd ((((baseChange P A B C D).product K).image (shear r)).card)) :
    StackOdd P K := by
  classical
  apply odd_stack_from_adapted_levels P K A B C D r hr
  have e : ((P.product K).image fun z =>
      (C*z.1.1+D*z.1.2, A*z.1.1+B*z.1.2+r*z.2)) =
      ((baseChange P A B C D).product K).image (shear r) := by
    ext v
    constructor
    · intro h
      obtain ⟨⟨p,k⟩,hz,rfl⟩ := mem_image.mp h
      have H := mem_product.mp hz
      exact mem_image.mpr ⟨((A*p.1+B*p.2,C*p.1+D*p.2),k),
        mem_product.mpr ⟨mem_image.mpr ⟨p,H.1,rfl⟩,H.2⟩,rfl⟩
    · intro h
      obtain ⟨⟨q,k⟩,hz,rfl⟩ := mem_image.mp h
      have H := mem_product.mp hz
      obtain ⟨p,hp,hq⟩ := mem_image.mp H.1
      change (A*p.1+B*p.2,C*p.1+D*p.2) = q at hq
      subst q
      exact mem_image.mpr ⟨(p,k),mem_product.mpr ⟨hp,H.2⟩,rfl⟩
  rw [e]
  exact ho

theorem least_odd_gap (K : Finset ℝ) (hk : 2 ≤ K.card) :
    ∃ b, VGap K b ∧ ∀ y, VGap K y → b ≤ y := by
  classical
  obtain ⟨b,hb,ho⟩ := height_has_odd_gap K hk
  let T := ((heightPairs K).image gap).filter (fun g =>
    Odd (((heightPairs K).filter fun z => gap z = g).card))
  have ht : T.Nonempty := ⟨b,mem_filter.mpr ⟨hb,ho⟩⟩
  refine ⟨T.min' ht,(mem_filter.mp (min'_mem _ _)).2,?_⟩
  intro y hy
  unfold VGap at hy
  have hp : 0 < ((heightPairs K).filter fun z => gap z = y).card := by
    rw [Nat.odd_iff] at hy
    omega
  obtain ⟨z,hz⟩ := card_pos.mp hp
  exact min'_le T y (mem_filter.mpr ⟨mem_image.mpr ⟨z,mem_filter.mp hz⟩,hy⟩)

theorem largest_odd_displacement (Q : Finset Plane) (ha : ∃ x, HGap Q x) :
    ∃ a, HGap Q a ∧ ∀ x, HGap Q x → x ≤ a := by
  classical
  let T := ((horizontalPairs Q).image displacement).filter (fun g =>
    Odd (((horizontalPairs Q).filter fun z => displacement z = g).card))
  have hmem (x : ℝ) (hx : HGap Q x) : x ∈ T := by
    unfold HGap at hx
    have hp : 0 < ((horizontalPairs Q).filter fun z => displacement z = x).card := by
      rw [Nat.odd_iff] at hx
      omega
    obtain ⟨z,hz⟩ := card_pos.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨z,mem_filter.mp hz⟩,hx⟩
  obtain ⟨x,hx⟩ := ha
  have ht : T.Nonempty := ⟨x,hmem x hx⟩
  exact ⟨T.max' ht,(mem_filter.mp (max'_mem _ _)).2,fun y hy => le_max' _ _ (hmem y hy)⟩

/-- If all scalar projections are even, an odd pair count is necessarily
offset by an odd number of distinct fibers of size 3 or 0 modulo 4. -/
theorem stack_forces_corrections (P : Finset Plane) (K : Finset ℝ) (hp : P.Nonempty)
    (hno : ¬StackOdd P K) (A B C D r : ℝ) (hr : 0 < r)
    (hm : Odd (gapMatches (baseChange P A B C D) K r).card) :
    Odd (corrections ((baseChange P A B C D).product K) (shear r)).card := by
  let Q := baseChange P A B C D
  have hK : Even K.card := by
    by_contra h
    exact hno (oddProjectionOddHeightStack P K hp (Nat.not_even_iff_odd.mp h))
  have hs := hK.mul_left Q.card
  have he : Even (((Q.product K).image (shear r)).card) := by
    by_contra h
    exact hno (stack_of_shear P K A B C D r hr (Nat.not_even_iff_odd.mp h))
  have hc := shear_mod_four Q K r hr
  change Odd (gapMatches Q K r).card at hm
  change Odd (corrections (Q.product K) (shear r)).card
  rw [Nat.even_iff] at hs he
  rw [Nat.odd_iff] at hm ⊢
  omega

/-- Only the height coordinates are needed to detect a whole correction
fiber. Repeated collinear base points of unrelated spacing play no role. -/
theorem shear_fiber_size (Q : Finset Plane) (K : Finset ℝ) (r : ℝ) (v : Plane) :
    ((Q.product K).filter (fun z => shear r z = v)).card =
    (K.filter fun k => (v.2-r*k,v.1) ∈ Q).card := by
  classical
  apply card_bij' (fun z _ => z.2) (fun k _ => ((v.2-r*k,v.1),k))
  · intro z hz
    have h := mem_filter.mp hz
    have hp := mem_product.mp h.1
    have hx : z.1.1 + r*z.2 = v.2 := congrArg Prod.snd h.2
    have hy : z.1.2 = v.1 := congrArg Prod.fst h.2
    have e : (v.2-r*z.2,v.1) = z.1 := Prod.ext (by dsimp; linarith) hy.symm
    exact mem_filter.mpr ⟨hp.2,e.symm ▸ hp.1⟩
  · intro k hk
    have h := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h.2,h.1⟩,by simp [shear]⟩
  · intro z hz
    have h := (mem_filter.mp hz).2
    have hx : z.1.1 + r*z.2 = v.2 := congrArg Prod.snd h
    have hy : z.1.2 = v.1 := congrArg Prod.fst h
    exact Prod.ext (Prod.ext (by dsimp; linarith) hy.symm) rfl
  · intro _ _
    rfl

/-- A forbidden configuration for any putative all-even stack. All
horizontal coordinates may be chosen separately for each test. -/
theorem stack_forces_pattern (P : Finset Plane) (K : Finset ℝ) (hp : P.Nonempty)
    (hno : ¬StackOdd P K) (A B C D a b : ℝ)
    (ha : HGap (baseChange P A B C D) a) (hb : VGap K b)
    (hmax : ∀ x, HGap (baseChange P A B C D) x → x ≤ a)
    (hmin : ∀ y, VGap K y → b ≤ y) :
    ∃ s t : ℝ, 2 < (K.filter fun k => (s-a/b*k,t) ∈ baseChange P A B C D).card := by
  classical
  obtain ⟨ha',hb',hm⟩ := extremal_matches _ _ _ _ ha hb hmax hmin
  have hc := stack_forces_corrections P K hp hno A B C D (a/b) (div_pos ha' hb') hm
  rw [Nat.odd_iff] at hc
  have hp' : 0 < (corrections ((baseChange P A B C D).product K) (shear (a/b))).card :=
    by omega
  obtain ⟨v,hv⟩ := card_pos.mp hp'
  have ht := three_of_correction hv
  rw [shear_fiber_size] at ht
  exact ⟨v.2,v.1,ht⟩

#print axioms stack_of_shear
#print axioms least_odd_gap
#print axioms largest_odd_displacement
#print axioms stack_forces_corrections
#print axioms shear_fiber_size
#print axioms stack_forces_pattern
end
end OddProjectionResearch
