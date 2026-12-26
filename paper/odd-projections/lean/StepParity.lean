import ShortStep
import StackRead
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable {K : Finset ℝ} {s : ℝ}

lemma zero_visible (w : Word) :
    (visible {0} 0 w).card = if w.2=∅ then 1 else 0 := by
  split
  · rename_i h
    simp [visible,h,filter_singleton]
  rename_i h
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr h
  have he : visible {0} 0 w = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,_,ht⟩ := mem_filter.mp hx
    exact ht _ hu (by simpa using hx)
  rw [he,card_empty]

theorem neighbor_total (hk : K.Nonempty) :
    K.card = 1 + ∑ w ∈ words K, (if w.2=∅ then copies K w else 0) := by
  have h := by_word {0} K 0
  simp only [flat_read _ _ hk,card_singleton,one_mul,zero_visible,mul_ite,mul_one,mul_zero] at h
  exact h

lemma step_present (K : Finset ℝ) {d : ℝ} (ho : Odd (steps K d).card) :
    ∃ x ∈ K, x+d ∈ K ∧ ∀ t ∈ K, x<t → x+d ≤ t := by
  obtain ⟨k,hk⟩ := ho
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (steps K d).card by omega)
  exact ⟨x,mem_filter.mp hx⟩

theorem no_large_odd (hk : K.Nonempty) (he : Even K.card)
    (hs : 0 < s) (hmin : ∀ x ∈ K, ∀ y ∈ K, x < y → s ≤ y-x)
    (hhigh : ∀ d, 2*s < d → Even (steps K d).card) :
    ∃ z, Pulse K z (z/2) := by
  by_contra hn
  have h : Even (∑ w ∈ words K, (if w.2=∅ then copies K w else 0)) := by
    apply all_even
    intro w hw
    split
    · rename_i h0
      have hp := hs.trans_le (spaced hw hmin).1
      rw [show w=(w.1,∅) from Prod.ext rfl h0,bare_count _ hp]
      rcases le_or_gt w.1 (2*s) with hle|hlt
      · rcases Nat.even_or_odd (steps K w.1).card with h1|h1
        · exact h1
        exact False.elim (hn (some_pulse hs hmin hp hle h1))
      exact hhigh _ hlt
    exact Even.zero
  obtain ⟨k,hk'⟩ := he
  obtain ⟨n,hn'⟩ := h
  have := neighbor_total hk
  omega

def DenseHeights (K : Finset ℝ) (s : ℝ) :=
  ∀ x ∈ K, ∀ y ∈ K, x < y → (∀ t ∈ K, x<t → y≤t) → y-x ≤ 2*s

lemma dense_even (h : DenseHeights K s) (hs : 0 < s) (d : ℝ) (hd : 2*s < d) :
    Even (steps K d).card := by
  rcases Nat.even_or_odd (steps K d).card with h1|h1
  · exact h1
  obtain ⟨x,hx,hy,ht⟩ := step_present K h1
  have := h x hx (x+d) hy (by linarith) ht
  linarith

#print axioms neighbor_total
#print axioms no_large_odd
#print axioms dense_even
end
end StackWindows
