import Mathlib

namespace Sliding

/-- A nonempty signed list of binary powers never cancels, and is short
enough to be unambiguous modulo twice the next power of two. -/
theorem signed (e : ℕ → ℤ) (b : ℕ) (h : ∀ i < b, |e i| ≤ 1) :
    |∑ i ∈ Finset.range b, e i * (2:ℤ)^i| < (2:ℤ)^b ∧
    ((∑ i ∈ Finset.range b, e i * (2:ℤ)^i) = 0 → ∀ i < b, e i = 0) := by
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨hs,hz⟩ := ih (fun i hi => h i (by omega))
    have hb := h b (by omega)
    have hm : |e b * (2:ℤ)^b| ≤ (2:ℤ)^b := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^b)]
      simpa using mul_le_mul_of_nonneg_right hb (by positivity : (0:ℤ)≤2^b)
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · have ht := abs_add_le (∑ i ∈ Finset.range b, e i * (2:ℤ)^i) (e b * (2:ℤ)^b)
      omega
    intro he i hi
    have hh := abs_le.mp hb
    have ht := abs_lt.mp hs
    have h0 : e b = 0 := by
      rcases show e b = -1 ∨ e b = 0 ∨ e b = 1 by omega with hb' | hb' | hb'
      · rw [hb', neg_one_mul] at he
        omega
      · exact hb'
      · rw [hb', one_mul] at he
        omega
    rw [h0,zero_mul,add_zero] at he
    rcases Nat.eq_or_lt_of_le (show i ≤ b by omega) with hi' | hi'
    · exact hi' ▸ h0
    exact hz he i hi'

theorem gap {z m : ℤ} (hm : 0 < m) (hz : z ≠ 0) (hb : |z| < m) (t : ℤ) :
    1 ≤ |z-t*(2*m)| := by
  have he : z-t*(2*m) ≠ 0 := by
    intro h
    have h' : z = t * (2*m) := by omega
    have ht : t ≠ 0 := by rintro rfl; simp at h'; contradiction
    have hv := mul_le_mul_of_nonneg_right (Int.one_le_abs ht) (by omega : 0 ≤ 2*m)
    rw [h',abs_mul,abs_of_pos (by omega : 0 < 2*m)] at hb
    omega
  exact Int.one_le_abs he

theorem separatedDigits (e : ℕ → ℤ) (b : ℕ) (h : ∀ i < b, |e i| ≤ 1)
    (hn : ∃ i < b, e i ≠ 0) (t : ℤ) :
    1 ≤ |(∑ i ∈ Finset.range b, e i * (2:ℤ)^i)-t*(2*2^b)| := by
  obtain ⟨hs,hz⟩ := signed e b h
  obtain ⟨i,hi,hne⟩ := hn
  exact gap (by positivity) (fun he => hne (hz he i hi)) hs t

end Sliding
#print axioms Sliding.signed
#print axioms Sliding.gap
#print axioms Sliding.separatedDigits
