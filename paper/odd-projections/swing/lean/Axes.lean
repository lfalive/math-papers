import AxisCount
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace PlanePair



theorem axes {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (h : ∀ p ∈ S, f p = 0 ∨ g p = 0)
    (hf : 0 ∈ S.image f) (hg : 0 ∈ S.image g)
    (hnf : ¬Odd (S.image f).card) (hng : ¬Odd (S.image g).card) :
    ∃ t : ℝ, t ≠ 0 ∧ Odd (S.image (fun p => f p + t*g p)).card := by
  let A := (S.filter (fun p => g p = 0)).image f
  let B := (S.image g).erase 0
  have e : A.erase 0 = (S.image f).erase 0 := by
    ext x
    simp only [A,mem_erase,mem_image,mem_filter]
    constructor
    · rintro ⟨hx,p,⟨hp,_⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hx,p,hp,rfl⟩
      exact ⟨hx,p,⟨hp,(h p hp).resolve_left hx⟩,rfl⟩
  have aux (K : Finset ℝ) (h0 : 0 ∈ K) (he : ¬Odd K.card) : Odd (K.erase 0).card := by
    have := card_pos.mpr (show K.Nonempty from ⟨_,h0⟩)
    rw [card_erase_of_mem h0]
    rw [Nat.odd_iff] at he ⊢
    omega
  have ha : Odd (A.erase 0).card := by rw [e];exact aux _ hf hnf
  obtain ⟨t,ht,ho⟩ := cross A B ha (aux _ hg hng) (notMem_erase _ _)
  have hu : S.image (fun p => f p + t*g p) = A ∪ times B t := by
    ext y
    simp only [A,B,times,mem_union,mem_image,mem_filter,mem_erase]
    constructor
    · rintro ⟨p,hp,rfl⟩
      by_cases hp0 : g p = 0
      · exact Or.inl ⟨p,⟨hp,hp0⟩,by simp [hp0]⟩
      · exact Or.inr ⟨_,⟨hp0,p,hp,rfl⟩,by simp [(h p hp).resolve_right hp0]⟩
    · rintro (⟨p,⟨hp,h0⟩,rfl⟩|⟨_,⟨h0,p,hp,rfl⟩,rfl⟩)
      · exact ⟨p,hp,by simp [h0]⟩
      · exact ⟨p,hp,by simp [(h p hp).resolve_right h0]⟩
  exact ⟨t,ht,by rwa [hu]⟩

#print axioms axes
end PlanePair
end
end OddProjectionResearch
