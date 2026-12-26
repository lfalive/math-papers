import ExtremeLayer

/-! Spatial form in normalized coordinates. -/
namespace OppositeTilts
open Finset
open scoped Classical
noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def HasOdd (S : Finset Point) : Prop :=
  ∃ a b t : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0) ∧
    Odd (S.image (fun p => a*p.1 + b*p.2.1 + t*p.2.2)).card

theorem spatial_test (S : Finset Point) (a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0)
    (hn : ∀ p ∈ S, 0 ≤ p.2.2)
    (h : ∀ p ∈ S, 0 < p.2.2 → ∃ q ∈ S, q.2.2 = p.2.2 ∧
      a*q.1 + b*q.2.1 = -(a*p.1 + b*p.2.1))
    (hz : ∃ p ∈ S, 0 < p.2.2 ∧ a*p.1 + b*p.2.1 = 0) : HasOdd S := by
  let f := fun p : Point => a*p.1 + b*p.2.1
  let U := S.filter (fun p => 0 < p.2.2)
  let A := (S.filter (fun p => p.2.2 = 0)).image f
  let B := U.image (fun p => (f p,p.2.2))
  have hp : ∀ p ∈ B, 0 < p.2 := by
    intro p he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hq).2
  have hb : Balanced B := by
    intro p he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    obtain ⟨hs,hv⟩ := mem_filter.mp hq
    obtain ⟨r,hr,e,k⟩ := h q hs hv
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,by rw [e]; exact hv⟩,Prod.ext k e⟩
  obtain ⟨p,hp',hv,he⟩ := hz
  obtain ⟨t,ht⟩ := extremeLayer B A hp hb
    ⟨p.2.2,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp',hv⟩,Prod.ext he rfl⟩⟩
  refine ⟨a,b,t,hne.imp_right Or.inl,?_⟩
  have eq : S.image (fun p => f p + t*p.2.2) = A ∪ atTilt B t := by
    ext x
    rw [mem_union]
    constructor
    · intro en
      obtain ⟨q,hq,rfl⟩ := mem_image.mp en
      rcases (hn q hq).eq_or_lt with e|e
      · exact Or.inl (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,e.symm⟩,by simp [e.symm]⟩)
      · exact Or.inr (mem_image.mpr ⟨(f q,q.2.2),
          mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,e⟩,rfl⟩,rfl⟩)
    rintro (en|en)
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp en
      obtain ⟨hq',he'⟩ := mem_filter.mp hq
      exact mem_image.mpr ⟨q,hq',by simp [he']⟩
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp en
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨q,(mem_filter.mp hq).1,rfl⟩
  rwa [← eq] at ht

/-- Every layer strictly above the bottom is invariant under the
    indicated half-turn. The bottom points are arbitrary. -/
theorem half_turn (S : Finset Point) (hne : S.Nonempty)
    (hn : ∀ p ∈ S, 0 ≤ p.2.2)
    (h : ∀ p ∈ S, 0 < p.2.2 → (-p.1,-p.2.1,p.2.2) ∈ S) : HasOdd S := by
  by_cases hp : ∃ p ∈ S, 0 < p.2.2
  · obtain ⟨p,hp,hv⟩ := hp
    obtain ⟨a,b,hu,h0⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a*p.1 + b*p.2.1 = 0 := by
      by_cases hl : p.1 = 0
      · exact ⟨1,0,Or.inl one_ne_zero,by simp [hl]⟩
      exact ⟨-p.2.1,p.1,Or.inr hl,by linarith⟩
    refine spatial_test S a b hu hn ?_ ⟨p,hp,hv,h0⟩
    intro q hq he
    exact ⟨(-q.1,-q.2.1,q.2.2),h q hq he,rfl,by dsimp;linarith⟩
  push Not at hp
  refine ⟨0,0,1,Or.inr (Or.inr one_ne_zero),?_⟩
  have e : S.image (fun p => 0*p.1 + 0*p.2.1 + 1*p.2.2) = {0} := by
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨p,hs,rfl⟩ := mem_image.mp hx
      simpa using le_antisymm (hp p hs) (hn p hs)
    rintro rfl
    obtain ⟨p,hs⟩ := hne
    exact mem_image.mpr ⟨p,hs,by simpa using le_antisymm (hp p hs) (hn p hs)⟩
  rw [e,card_singleton]
  exact ⟨0,rfl⟩

end
end OppositeTilts

#print axioms OppositeTilts.spatial_test
#print axioms OppositeTilts.half_turn
