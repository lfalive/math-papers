import DigitCover
import DigitMass

namespace DigitWindow
open Finset
variable {b R k u P L d : ℕ} {w : List ℕ} {c : ℕ → Bool} {z : Bool}

def picks (c : ℕ → Bool) (z : Bool) (u i : ℕ) :=
  (range u).filter (fun j => c (i+j) = z)

theorem pick_count (i : ℕ) :
    (picks c z u i).card = box u (shade c z) i := by
  simp [picks,box,shade]

def RunBound (b L : ℕ) (c : ℕ → Bool) (z : Bool) :=
  ∀ i < b, c i = z → ∃ t ≤ L, b ≤ i+t ∨ c (i+t) ≠ z

theorem pick_bound (h : RunBound b L c z) (i : ℕ) (hi : i+u ≤ b) :
    short (picks c z u i) L := by
  intro j hj
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  have hu := mem_range.mp hj
  obtain ⟨t,ht,he⟩ := h (i+j) (by omega) hc
  refine ⟨t,ht,?_⟩
  intro hmem
  obtain ⟨hm,hw⟩ := mem_filter.mp hmem
  have := mem_range.mp hm
  rw [← Nat.add_assoc] at hw
  rcases he with h'|h'
  · omega
  exact h' hw

def marks (c : ℕ → Bool) (z : Bool) (u i : ℕ) := (marked (picks c z u i)).card

theorem marks_le (i : ℕ) : marks c z u i ≤ u+2 := by
  have hh := slots_card (show picks c z u i ⊆ range u from filter_subset _ _)
  unfold marks
  rw [← hh]
  simpa using (card_le_univ (slots u (picks c z u i)))

/-- An integer lower bound for the mean number of marked edges. -/
def admissible (k u L d : ℕ) :=
  (2 * 2^k * L) * d + 2*(L+1)*u ≤ (L+1) * 2^k * u

theorem gain (h : Windows (shade c z) w b R k u)
    (hc : RunBound b L c z) (hl : 0 < L) (hd : admissible k u L d) :
    d * w.length ≤ ∑ i, marks c z u (w.get i) := by
  have he : (L+1)*mass w (box u (shade c z)) ≤ L * ∑ i, marks c z u (w.get i) := by
    rw [mass_sum,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← pick_count]
    exact marked_card _ L (pick_bound hc _ (h.inside _ (List.get_mem ..)))
  have hj := Nat.mul_le_mul_left (L+1) h.density
  have hh := Nat.mul_le_mul_left (2*2^k) he
  have hw := Nat.mul_le_mul_right w.length (show _ from hd)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*2^k*L by positivity)
  linarith only [hj,hh,hw]

#print axioms gain
end DigitWindow
