import Turning
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable {P : Finset Plane} {K : Finset ℝ} {d c : ℝ}

lemma flat_read (A K : Finset ℝ) (hk : K.Nonempty) :
    (A ×ˢ K).image (project 0) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨y,k⟩,h,rfl⟩ := mem_image.mp hx
    simpa [project] using (mem_product.mp h).1
  intro hx
  obtain ⟨k,hk⟩ := hk
  exact mem_image.mpr ⟨(x,k),mem_product.mpr ⟨hx,hk⟩,by simp [project]⟩

theorem read_pulse (hP : P.Nonempty) (hK : K.Nonempty) (h : Pulse K d c) :
    ∃ a b r : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      Odd (((P.image (read a b)) ×ˢ K).image (project r)).card := by
  obtain ⟨a,b,hn,lo,hi,hlo,hhi,hbound,hm⟩ := turn P hP h.mark.1 h.mark.2
  let A := P.image (read a b)
  rcases Nat.even_or_odd A.card with he|ho
  · have lt : lo < hi := by
      apply lt_of_le_of_ne (hbound hi hhi).1
      intro eq
      have hsingle : A = {lo} := eq_singleton_iff_unique_mem.mpr
        ⟨hlo,fun x hx => le_antisymm ((hbound x hx).2.trans eq.ge) (hbound x hx).1⟩
      obtain ⟨k,hk⟩ := he
      rw [hsingle,card_singleton] at hk
      omega
    have hd := h.mark.1.trans h.mark.2
    let r := (hi-lo)/d
    have hf : Frame A r d lo hi :=
      ⟨div_pos (sub_pos.mpr lt) hd,div_mul_cancel₀ _ hd.ne',hlo,hhi,hbound⟩
    exact ⟨a,b,r,hn,pulse_count h hf hm (he.mul_right _)⟩
  exact ⟨a,b,0,hn,by rw [flat_read _ _ hK];exact ho⟩

#print axioms flat_read
#print axioms read_pulse
end
end StackWindows
