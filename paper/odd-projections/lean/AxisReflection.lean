import AxisDiamond
namespace OddProjectionResearch
open Finset
noncomputable section

/-- A unique unmatched element forces odd size. -/
theorem unmatched_odd {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hi : Function.Involutive f) (w : α) (hw : w ∈ S)
    (hw' : f w ∉ S) (hc : ∀ z ∈ S, z ≠ w → f z ∈ S)
    (hf : ∀ z ∈ S, f z ≠ z) : Odd S.card := by
  classical
  have ev (T : Finset α) (hT : ∀ x ∈ T, f x ∈ T) (hn : ∀ x ∈ T, f x ≠ x) :
      Even T.card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with rfl|⟨a,ha⟩
      · simp
      have hb := mem_erase.mpr ⟨hn a ha,hT a ha⟩
      let U := (T.erase a).erase (f a)
      have hm : U.card + 2 = T.card := by
        dsimp [U]
        rw [card_erase_of_mem hb, card_erase_of_mem ha]
        have hp := card_pos.mpr (show (T.erase a).Nonempty from ⟨f a,hb⟩)
        rw [card_erase_of_mem ha] at hp
        omega
      have hu : U ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
      have hsub : U ⊂ T := ⟨hu,fun h => by have := card_le_card h;omega⟩
      have hstable (x : α) (hx : x ∈ U) : f x ∈ U := by
        obtain ⟨h1,h2⟩ := mem_erase.mp hx
        obtain ⟨h3,h4⟩ := mem_erase.mp h2
        refine mem_erase.mpr ⟨fun h => h3 (hi.injective h),mem_erase.mpr ⟨?_,hT x h4⟩⟩
        intro h
        exact h1 ((hi x).symm.trans (congrArg f h))
      rw [←hm]
      exact (ih U hsub hstable (fun x hx => hn x (hu hx))).add (by decide)
  have h := ev (S.erase w) (by
    intro x hx
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨?_,hc x hx hx'⟩
    intro h
    exact hw' (by rw [← h,hi x];exact hx))
    (fun z hz => hf z (mem_erase.mp hz).2)
  rw [card_erase_of_mem hw,Nat.even_iff] at h
  have hp := card_pos.mpr (show S.Nonempty from ⟨w,hw⟩)
  rw [Nat.odd_iff]
  omega

theorem no_axis_midpoint {P : Finset Plane} (ht : AxisTriples P)
    {x y z : Plane} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (h1 : x.1 ≠ y.1) (h2 : x.2 ≠ y.2)
    (e1 : 2*z.1=x.1+y.1) (e2 : 2*z.2=x.2+y.2) : False := by
  let a := x.2-y.2
  let b := y.1-x.1
  let t := a*x.1+b*x.2
  have hh := ht a b t (sub_ne_zero.mpr h2) (sub_ne_zero.mpr (Ne.symm h1))
  have ey : a*y.1+b*y.2=t := by dsimp [t,a,b];ring
  have ez : a*z.1+b*z.2=t := by
    dsimp [t,a,b]
    linear_combination (x.2-y.2)/2*e1 + (y.1-x.1)/2*e2
  apply (not_lt_of_ge hh)
  refine two_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,y,mem_filter.mpr ⟨hy,ey⟩,
    z,mem_filter.mpr ⟨hz,ez⟩,fun h => h1 (congrArg Prod.fst h),?_,?_⟩
  · intro h
    apply h1
    rw [←h] at e1
    linarith
  · intro h
    apply h1
    rw [←h] at e1
    linarith

def defect (P : Finset Plane) (p : Plane) : Prop := p ∈ P ∧ -p ∉ P

/-- For an unmatched point b and a symmetric endpoint ±a, the step
a+b has the unpaired representative (-a,b). Any other asymmetric
representation must use an additional defective endpoint. -/
theorem defect_pair {P : Finset Plane} (ht : AxisTriples P) (he : AxisEven P)
    {a b : Plane} (ha : a ∈ P) (ha' : -a ∈ P) (hb : defect P b)
    (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2)
    (hu : a.1+b.1 ≠ 0) (hv : a.2+b.2 ≠ 0)
    (hun : ∀ x ∈ P, ∀ y ∈ P, y.1-x.1 = a.1+b.1 → y.2-x.2 = a.2+b.2 →
      (defect P x ∨ defect P y) → x = -a ∧ y = b) : False := by
  classical
  let S := steps P (a.1+b.1) (a.2+b.2)
  let f (z : Plane × Plane) : Plane × Plane := (-z.2,-z.1)
  have hi : Function.Involutive f := by intro z; simp [f]
  have hw : (-a,b) ∈ S :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha',hb.1⟩,by simp;ring,by simp;ring⟩
  have ho : Odd S.card := by
    apply unmatched_odd S f hi (-a,b) hw
    · intro h
      exact hb.2 (mem_product.mp (mem_filter.mp h).1).1
    · rintro ⟨x,y⟩ hz hne
      obtain ⟨hxy,hx,hy⟩ := mem_filter.mp hz
      obtain ⟨hx',hy'⟩ := mem_product.mp hxy
      have hn : ¬(defect P x ∨ defect P y) := by
        intro h
        have HH := hun x hx' y hy' hx hy h
        exact hne (Prod.ext HH.1 HH.2)
      have hnx : -x ∈ P := by by_contra h;exact hn (Or.inl ⟨hx',h⟩)
      have hny : -y ∈ P := by by_contra h;exact hn (Or.inr ⟨hy',h⟩)
      change y.1-x.1 = a.1+b.1 at hx
      change y.2-x.2 = a.2+b.2 at hy
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hny,hnx⟩,?_,?_⟩ <;>
        simp only [f,Prod.fst_neg,Prod.snd_neg] <;> linarith
    · rintro ⟨x,y⟩ hz hfix
      obtain ⟨hxy,hx,hy⟩ := mem_filter.mp hz
      have h : -y = x := congrArg Prod.fst hfix
      change y.1-x.1 = a.1+b.1 at hx
      change y.2-x.2 = a.2+b.2 at hy
      rw [←h] at hx hy
      simp only [Prod.fst_neg,Prod.snd_neg] at hx hy
      exact no_axis_midpoint ht ha hb.1 (mem_product.mp hxy).2 h1 h2
        (by linarith) (by linarith)
  exact (Nat.not_even_iff_odd.mpr ho) (he _ _ hu hv)

#print axioms unmatched_odd
#print axioms no_axis_midpoint
#print axioms defect_pair
end
end OddProjectionResearch
