import ReflectCore

/-! The complete one-dimensional projection argument for a balanced
    core and an arbitrary additional extreme layer. -/
namespace OppositeTilts
open Finset
open scoped Classical
noncomputable section

variable {S : Finset (ℝ × ℝ)}

theorem upper (hs : S.Nonempty) (hp : ∀ q ∈ S, 0 < q.2) (hb : Balanced S)
    (U P : Finset ℝ) (hd : Disjoint U P) (hsym : ∀ x, x ∈ P ↔ -x ∈ P)
    (M : ℝ) (hm : M ∈ U) (hu : ∀ x ∈ U, x ≤ M) (hl : ∀ x ∈ U, -M < x) :
    ∃ t, Odd (U ∪ P ∪ atTilt S t).card := by
  obtain ⟨t,h1,h2⟩ := reach S hs hp M
  have h3 (y : ℝ) (hy : y ∈ atTilt S (-t)) : y ≤ -M := by
    have h := h2 (-y) ((reflects hb t (-y)).mpr (by simpa))
    linarith
  have h4 : (P ∪ atTilt S t).card = (P ∪ atTilt S (-t)).card := by
    refine mirrorCard _ _ fun x => ?_
    rw [mem_union,mem_union]
    exact or_congr (hsym x) (reflects hb t x)
  exact (consecutive (contrast U P _ _ M hd hm hu hl h1 h2 h3 h4)).elim
    (fun h => ⟨t,h⟩) (fun h => ⟨-t,h⟩)

theorem unpaired (hs : S.Nonempty) (hp : ∀ q ∈ S, 0 < q.2) (hb : Balanced S)
    (U P : Finset ℝ) (hd : Disjoint U P) (hsym : ∀ x, x ∈ P ↔ -x ∈ P)
    (hne : U.Nonempty) (hu : ∀ x ∈ U, -x ∉ U) :
    ∃ t, Odd (U ∪ P ∪ atTilt S t).card := by
  let M := U.max' hne
  let m := U.min' hne
  have hM : M ∈ U := U.max'_mem _
  have hm : m ∈ U := U.min'_mem _
  have h1 (x : ℝ) (hx : x ∈ U) : x ≤ M := U.le_max' x hx
  have h2 (x : ℝ) (hx : x ∈ U) : m ≤ x := U.min'_le x hx
  have ne : -M ≠ m := fun e => hu M hM (e.symm ▸ hm)
  rcases lt_or_gt_of_ne ne with h|h
  · exact upper hs hp hb U P hd hsym M hM h1 (fun x hx => lt_of_lt_of_le h (h2 x hx))
  let V := U.image Neg.neg
  have hv (v : ℝ) : v ∈ V ↔ -v ∈ U := by
    constructor
    · intro he
      obtain ⟨u,hx,rfl⟩ := mem_image.mp he
      simpa
    · exact fun he => mem_image.mpr ⟨-v,he,neg_neg _⟩
  have hd' : Disjoint V P :=
    disjoint_left.mpr fun v h₁ h₂ =>
      disjoint_left.mp hd ((hv v).mp h₁) ((hsym v).mp h₂)
  obtain ⟨t,ht⟩ := upper hs hp hb V P hd' hsym (-m) (mem_image_of_mem _ hm)
    (by intro x hx; linarith [h2 (-x) ((hv x).mp hx)])
    (by intro x hx; linarith [h1 (-x) ((hv x).mp hx)])
  refine ⟨-t,?_⟩
  have e : (V ∪ P ∪ atTilt S t).card = (U ∪ P ∪ atTilt S (-t)).card := by
    refine mirrorCard _ _ fun x => ?_
    simp only [mem_union]
    exact or_congr (or_congr (hv x) (hsym x)) (reflects hb t x)
  rwa [← e]

theorem extremeLayer (S : Finset (ℝ × ℝ)) (A : Finset ℝ)
    (hp : ∀ q ∈ S, 0 < q.2) (hb : Balanced S) (hz : ∃ z, (0,z) ∈ S) :
    ∃ t, Odd (A ∪ atTilt S t).card := by
  obtain ⟨z,hz⟩ := hz
  let U := A.filter (fun x => -x ∉ A)
  let P := A.filter (fun x => -x ∈ A)
  have eu : A = U ∪ P := by
    ext x
    simp only [U,P,mem_union,mem_filter]
    tauto
  have hd : Disjoint U P := by
    exact disjoint_left.mpr fun _ hx h => (mem_filter.mp hx).2 (mem_filter.mp h).2
  have hs (x : ℝ) : x ∈ P ↔ -x ∈ P := by simp [P,and_comm]
  rw [eu]
  by_cases he : U.Nonempty
  · exact unpaired ⟨(0,z),hz⟩ hp hb U P hd hs he (fun _ hu hx =>
      (mem_filter.mp hu).2 (mem_filter.mp hx).1)
  rw [not_nonempty_iff_eq_empty.mp he,empty_union]
  refine ⟨0,mirrorOdd _ (mem_union_right _ (mem_image.mpr ⟨(0,z),hz,by simp⟩)) ?_⟩
  intro x
  rw [mem_union,mem_union]
  exact or_congr (hs x) (by simpa only [neg_zero] using reflects hb 0 x)

end
end OppositeTilts

#print axioms OppositeTilts.upper
#print axioms OppositeTilts.unpaired
#print axioms OppositeTilts.extremeLayer
