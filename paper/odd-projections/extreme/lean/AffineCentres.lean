import HalfTurnFace

/-! The same assertion with arbitrary bottom height and with a
    common line of centres transverse to the horizontal layers. -/
namespace OppositeTilts
open Finset
open scoped Classical

theorem linear_centres (S : Finset Point) (hne : S.Nonempty) (h u v c d : ℝ)
    (hn : ∀ p ∈ S, h ≤ p.2.2)
    (hs : ∀ p ∈ S, h < p.2.2 →
       (2*(c+u*p.2.2)-p.1, 2*(d+v*p.2.2)-p.2.1, p.2.2) ∈ S) :
    HasOdd S := by
  let F := fun p : Point => (p.1-(c+u*p.2.2),p.2.1-(d+v*p.2.2),p.2.2-h)
  have ho : ∀ q ∈ S.image F, 0 ≤ q.2.2 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact sub_nonneg.mpr (hn _ hp)
  have hr : ∀ q ∈ S.image F, 0 < q.2.2 → (-q.1,-q.2.1,q.2.2) ∈ S.image F := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    intro hpos
    refine mem_image.mpr ⟨_,hs p hp (sub_pos.mp hpos),?_⟩
    apply Prod.ext
    · dsimp [F]
      linarith
    · apply Prod.ext
      · dsimp [F]
        linarith
      · rfl
  obtain ⟨a,b,t,hnz,hodd⟩ := half_turn (S.image F) (hne.image _) ho hr
  refine ⟨a,b,t-a*u-b*v,?_,?_⟩
  · by_cases ha : a = 0
    · by_cases hb : b = 0
      · simpa [ha,hb] using hnz
      · exact Or.inr (Or.inl hb)
    · exact Or.inl ha
  let C := a*c+b*d+t*h
  have hi : Function.Injective (fun x : ℝ => x-C) := fun _ _ e => sub_left_inj.mp e
  have eq : ((S.image F).image (fun p => a*p.1+b*p.2.1+t*p.2.2)) =
      (S.image (fun p => a*p.1+b*p.2.1+(t-a*u-b*v)*p.2.2)).image (fun x => x-C) := by
    rw [image_image,image_image]
    apply image_congr
    intro p _
    dsimp [F,C]
    linarith
  rwa [eq,card_image_of_injective _ hi] at hodd

end OppositeTilts

#print axioms OppositeTilts.linear_centres
