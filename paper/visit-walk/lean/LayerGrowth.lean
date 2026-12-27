import LayerCover

namespace VisitWalk
open Finset

variable {n t : ℕ} {C : ℕ → Finset ℤ}

/-- In the layer d steps below the top, at least the last 2^d + 1 positions
on the positive side are used, or all the positive positions if fewer. -/
theorem Cover.suffix (hc : Cover n C) (m d : ℕ) (h : m+d = n)
    (j : ℕ) (hj : j ≤ 2^d) (hjm : j < m) : (m : ℤ) - j ∈ C m := by
  induction d generalizing m j with
  | zero =>
    simp only [pow_zero] at hj
    rw [Nat.add_zero] at h
    have hz : 0 ∈ C m := h.symm ▸ hc.root
    have hm : (m : ℤ) ∈ C m := by simpa [shift] using hc.step m 0 hz
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simpa using hm
    have hp : (0:ℤ) < m := by omega
    have e : (m:ℤ)-j = shift m (m:ℤ) := by rw [shift,ite_eq_left hp]; omega
    rw [e]; exact hc.step _ _ hm
  | succ d ih =>
    rw [pow_succ] at hj
    let i := (j+1)/2
    have hi : i ≤ 2^d := by unfold i; omega
    have him : i < m+1 := by unfold i; omega
    let x : ℤ := (↑(m+1 : ℕ):ℤ) - i
    have hx : x ∈ C (m+1) := ih _ (by omega) i hi him
    have hp : 0 < x := by unfold x; omega
    by_cases he : j = 2*i
    · have hv := hc.step _ _ hx
      rw [show shift (m+1) x = (m:ℤ)-j by rw [shift,ite_eq_left hp]; unfold x; omega] at hv
      exact hc.lower _ _ hv (by rw [box,mem_Icc]; omega)
    · have hk := hc.lower m x hx (by rw [box,mem_Icc]; unfold x i; omega)
      have hv := hc.step _ _ hk
      rw [show shift m x = (m:ℤ)-j by rw [shift,ite_eq_left hp]; unfold x i; omega] at hv
      exact hv

/-- At fixed layer m every point has an iterated predecessor on the positive side. -/
theorem Cover.full_if_positive (hc : Cover n C) (m : ℕ)
    (hp : ∀ x : ℤ, 0 < x → x ≤ m → x ∈ C m) : C m = box m := by
  apply Subset.antisymm (hc.small m)
  intro y hy
  rw [box,mem_Icc] at hy
  suffices h : ∀ k : ℕ, 0 < k → k ≤ 2*m → (k:ℤ) - m ∈ C m by
    have he : y = ((y + m).toNat:ℤ) - m := by omega
    rw [he]; exact h _ (by omega) (by omega)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hkm
    by_cases he : 2*(k/2) = k
    · have hv := hc.step _ _ (ih (k/2) (by omega) (by omega) (by omega))
      have hn : ¬ 0 < ((↑(k/2 : ℕ)):ℤ) - m := by omega
      rw [shift,ite_eq_right hn] at hv
      rwa [show (k:ℤ) - m = 2 * (↑(k/2 : ℕ) - (m:ℤ)) + m by omega]
    · have hv := hc.step _ _ (hp (↑((k+1)/2 : ℕ)) (by omega) (by omega))
      rw [shift,ite_eq_left (by omega)] at hv
      rwa [show (k:ℤ) - m = 2 * ↑((k+1)/2 : ℕ) - (m:ℤ) - 1 by omega]

theorem Cover.full (hc : Cover n C) (m d : ℕ) (h : m+d = n)
    (hl : m ≤ 2^d+1) : C m = box m := by
  apply hc.full_if_positive
  intro x hx hxm
  have he : x = (m:ℤ) - ↑((m:ℤ)-x).toNat := by omega
  rw [he]
  exact hc.suffix _ _ h _ (by omega) (by omega)

theorem Cover.initial (hc : Cover n C) (m d : ℕ) (h : m+d = n)
    (hl : m ≤ 2^d+1) : m*(m+1) ≤ mass n C := by
  rw [← box_sum]
  have he : (∑ k ∈ range (m+1), (box k).card) = ∑ k ∈ range (m+1), (C k).card := by
    apply sum_congr rfl
    intro k hk
    have hkm := mem_range.mp hk
    rw [hc.full k (n-k) (by omega) (by
      have hlk : 2^d ≤ (2:ℕ)^(n-k) := Nat.pow_le_pow_right (by omega) (by omega)
      omega)]
  rw [he,mass]
  exact sum_le_sum_of_subset (range_mono (by omega))

#print axioms Cover.full
#print axioms Cover.initial

end VisitWalk
