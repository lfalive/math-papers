import Multiplicity
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


structure Frame (A : Finset ℝ) (r d lo hi : ℝ) : Prop where
  rise : 0 < r
  width : r*d = hi-lo
  low : lo ∈ A
  high : hi ∈ A
  bound : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi

variable {A K : Finset ℝ} {r d c lo hi : ℝ}

lemma Frame.ends (h : Frame A r d lo hi) {w : Word} (hw : d ≤ w.1)
    {x : ℝ} (hx : x ∈ visible A r w) : x=hi ∧ w.1=d := by
  obtain ⟨h1,h2,_⟩ := mem_filter.mp hx
  have ha := (h.bound _ h1).2
  have hb := (h.bound _ h2).1
  have hc := mul_le_mul_of_nonneg_left hw h.rise.le
  exact ⟨by linarith [h.width],mul_left_cancel₀ h.rise.ne' (by linarith [h.width])⟩

lemma Frame.one (h : Frame A r d lo hi) : visible A r (d,∅) = {hi} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_filter.mpr ⟨h.high,?_,by simp⟩,fun _ hx => (h.ends le_rfl hx).1⟩
  change hi-r*d ∈ A
  rw [h.width,sub_sub_cancel]
  exact h.low

theorem pulse_count (hp : Pulse K d c) (h : Frame A r d lo hi)
    (hm : hi-r*c ∈ A) (he : Even (A.card*K.card)) :
    Odd ((A ×ˢ K).image (project r)).card := by
  let f (w : Word) := copies K w * (visible A r w).card
  let t : Word := (d,∅)
  have h1 : Odd (f t) := by
    simp only [f,t,h.one,card_singleton,mul_one]
    exact hp.bare
  have h2 : Even (∑ w ∈ (words K).erase t, f w) := by
    apply all_even
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    rcases Nat.even_or_odd (copies K w) with hh|hh
    · exact hh.mul_right _
    have hle : d ≤ w.1 := by
      by_contra! ha
      obtain ⟨k,hk⟩ := hp.prior w hw ha
      obtain ⟨m,hmo⟩ := hh
      omega
    have hv : visible A r w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨rfl,hd⟩ := h.ends hle hx
      have hn : w.2.Nonempty := nonempty_iff_ne_empty.mpr (fun he => hne (Prod.ext hd he))
      exact (mem_filter.mp hx).2.2 c (hp.through w hw hd hn hh) hm
    simp [f,hv]
  have h3 : (∑ w ∈ words K, f w) = f t + ∑ w ∈ (words K).erase t, f w :=
    (add_sum_erase _ _ (occurs hp.bare)).symm
  have h4 := by_word A K r
  change A.card*K.card = _ + ∑ w ∈ words K, f w at h4
  rw [h3] at h4
  obtain ⟨k,hk⟩ := he
  obtain ⟨n,hn⟩ := h1
  obtain ⟨m,hmo⟩ := h2
  exact ⟨k-n-m-1,by omega⟩

#print axioms Frame.ends
#print axioms pulse_count
end
end StackWindows
