import LastHit
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


theorem next_count (A K : Finset ℝ) (r : ℝ) :
    (∑ e ∈ endpoints K, (visible A r (shape K e)).card) = (hits A K r).card := by
  let S := (endpoints K).sigma fun e => visible A r (shape K e)
  have hm (a b x : ℝ) (h : Sigma.mk (β := fun _ : ℝ × ℝ => ℝ) (a,b) x ∈ S) :
      a ∈ K ∧ x ∈ A ∧ b ∈ follow A K r x a ∧ ∀ t ∈ follow A K r x a, b ≤ t := by
    obtain ⟨he,hv⟩ := mem_sigma.mp h
    have ha : a ∈ K := (mem_product.mp (mem_filter.mp he).1).1
    have hx : x ∈ A := (mem_filter.mp hv).1
    exact ⟨ha,hx,(first_hit ha hx).mp ⟨he,hv⟩⟩
  rw [← card_sigma]
  change S.card = _
  apply card_bij (fun z _ => (z.2,z.1.1))
  · rintro ⟨⟨a,b⟩,x⟩ h
    obtain ⟨ha,hx,hf,_⟩ := hm _ _ _ h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,ha⟩,b,hf⟩
  · rintro ⟨⟨a,b⟩,x⟩ h ⟨⟨c,d⟩,y⟩ g e
    change (x,a)=(y,c) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨_,_,h1,h2⟩ := hm _ _ _ h
    obtain ⟨_,_,g1,g2⟩ := hm _ _ _ g
    have : b=d := le_antisymm (h2 _ g1) (g2 _ h1)
    subst d
    rfl
  rintro ⟨x,a⟩ h
  obtain ⟨hx,hne⟩ := mem_filter.mp h
  obtain ⟨hx,ha⟩ := mem_product.mp hx
  let b := (follow A K r x a).min' hne
  exact ⟨⟨(a,b),x⟩,mem_sigma.mpr ((first_hit ha hx).mpr
    ⟨min'_mem _ hne,fun t ht => min'_le _ _ ht⟩),rfl⟩

theorem exact_count (A K : Finset ℝ) (r : ℝ) :
    A.card*K.card = ((A ×ˢ K).image (project r)).card +
      ∑ e ∈ endpoints K, (visible A r (shape K e)).card := by
  rw [next_count,count_hits]

#print axioms next_count
#print axioms exact_count
end
end StackWindows
