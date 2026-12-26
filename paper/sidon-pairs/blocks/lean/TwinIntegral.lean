import TwinShift
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

namespace Integral

variable {L : ℤ → Finset ℤ} {S : Finset ℤ} {m : ℕ}

def recover (m : ℕ) (f : ℕ → ℕ) (i : ℤ) := decode m (f (shift m i))

lemma transfer (hw : Wide m L S)
    (hf : Feasible (lists m L) (S.image (shift m)) (S.image (shift m))) :
    Selected L S := by
  obtain ⟨f,hf⟩ := hf
  have hm (i) (hi : i ∈ S) : f (shift m i) ∈ lists m L (shift m i) :=
    hf.fromList _ (mem_image_of_mem _ hi)
  have hn (i) (hi : i ∈ S) : f (shift m i) ≤ shift m i :=
    list_sound hw _ (mem_image_of_mem _ hi) _ (hm _ hi)
  have he : (ends f (S.image (shift m))).image (decode m) = Ends (recover m f) S := by
    rw [ends,image_union,image_image,image_image,image_image,image_image,Ends]
    congr 1
    refine image_congr (fun i hi => ?_)
    dsimp [decode,recover]
    have h1 := hn _ hi
    have h2 := back hw hi
    omega
  refine ⟨recover m f,?_,?_,?_⟩
  · intro i hi
    have h0 := hm i hi
    rw [shifted_lists hw hi] at h0
    obtain ⟨x,hx,e⟩ := mem_image.mp h0
    have h1 := hw.entry i hi x hx
    rw [recover,←e,decode,encode]
    exact (show ((x+(m:ℤ)).toNat:ℤ)-m=x by omega).symm ▸ hx
  · have hd : Function.Injective (decode m) := by
      intro x y h
      unfold decode at h
      omega
    rw [←he,card_image_of_injective _ hd,hf.size,shift_card hw]
  rw [←he]
  intro a ha b hb c hc d hd eqn
  obtain ⟨a,hha,rfl⟩ := mem_image.mp ha
  obtain ⟨b,hhb,rfl⟩ := mem_image.mp hb
  obtain ⟨c,hhc,rfl⟩ := mem_image.mp hc
  obtain ⟨d,hhd,rfl⟩ := mem_image.mp hd
  unfold decode at eqn ⊢
  have := hf.sidon a hha b hhb c hhc d hhd (by omega)
  omega

theorem integers
    (hb : ∀ i ∈ S, Improved.threshold (S.card-1) < (L i).card) : Selected L S := by
  have hw := enough_space L S
  apply transfer hw
  apply Improved.sufficient (list_sound hw)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [shift_card hw,list_card hw hi]
  exact hb i hi

#print axioms transfer
#print axioms integers
end Integral
end
end JointGrid.Whole
