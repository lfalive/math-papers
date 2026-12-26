import NextHit
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


theorem last_hit (A K : Finset ℝ) (r : ℝ) :
    ((A ×ˢ K) \ hits A K r).card = ((A ×ˢ K).image (project r)).card := by
  let T := (A ×ˢ K) \ hits A K r
  have aux (x a y b : ℝ) (h : (x,a) ∈ T) (g : (y,b) ∈ T)
      (he : project r (x,a)=project r (y,b)) : b ≤ a := by
    by_contra! ha
    have hg := mem_product.mp (mem_sdiff.mp g).1
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, b,
      mem_filter.mpr ⟨hg.2,ha,(same_iff.mp he).symm ▸ hg.1⟩⟩)
  have inj : Set.InjOn (project r) T := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    have eq := le_antisymm (aux _ _ _ _ hy hx he.symm) (aux _ _ _ _ hx hy he)
    subst b
    have h : x=y := by simpa using same_iff.mp he
    exact Prod.ext h rfl
  have im : T.image (project r) = (A ×ˢ K).image (project r) := by
    apply Subset.antisymm (image_subset_image sdiff_subset)
    intro v hv
    obtain ⟨⟨x,a⟩,hh,rfl⟩ := mem_image.mp hv
    obtain ⟨hx,ha⟩ := mem_product.mp hh
    let B := K.filter fun b => x-r*(b-a) ∈ A
    have ha' : a ∈ B := mem_filter.mpr ⟨ha,by simpa using hx⟩
    let b := B.max' ⟨_,ha'⟩
    have hb : b ∈ B := max'_mem _ _
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    refine mem_image.mpr ⟨(x-r*(b-a),b),mem_sdiff.mpr ⟨mem_product.mpr ⟨hb2,hb1⟩,?_⟩,(same r x a b).symm⟩
    intro he
    obtain ⟨c,hc⟩ := (mem_filter.mp he).2
    obtain ⟨hc,hbc,hc'⟩ := mem_filter.mp hc
    have hc2 : c ∈ B := mem_filter.mpr ⟨hc,by
      rw [show x-r*(c-a)=x-r*(b-a)-r*(c-b) by ring]
      exact hc'⟩
    exact hbc.not_ge (le_max' _ _ hc2)
  rw [← im,card_image_of_injOn inj]

theorem count_hits (A K : Finset ℝ) (r : ℝ) :
    A.card*K.card = ((A ×ˢ K).image (project r)).card + (hits A K r).card := by
  rw [←last_hit, ←card_product]
  exact (card_sdiff_add_card_eq_card (filter_subset _ _)).symm

#print axioms last_hit
#print axioms count_hits
end
end StackWindows
