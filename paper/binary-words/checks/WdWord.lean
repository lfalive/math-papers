import WdWalk

/-! From the greedy walk to a single natural number containing every word.
Little-endian windows here are exactly the quotients and remainders used
in the two-summand problem. -/
open Finset
namespace BinaryDictionary

def Seen (M : ℕ) (A : Finset ℕ) (z : ℕ) : Prop :=
  ∀ w ∈ A, ∃ j < A.card, z/2^j%(2*M) = w

theorem window_eq {t j M z w : ℕ} (h : z % (2^t*M) = w % (2^t*M)) (hj : j<t) :
    z/2^j%(2*M) = w/2^j%(2*M) := by
  have hd : 2^j*(2*M) ∣ 2^t*M := by
    rw [← mul_assoc, ← pow_succ]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hj) M
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self w,
    ← Nat.mod_mod_of_dvd z hd, h,Nat.mod_mod_of_dvd w hd]

variable {M v e z : ℕ} {A : Finset ℕ}

theorem extend (a : Walk M A v) (s : Seen M A z) (h : z/2^A.card = v)
    (he : e=v ∨ e=v+M) (free : e ∉ A) :
    ∃ w, Seen M (insert e A) w ∧ w/2^(insert e A).card = e/2 := by
  obtain ⟨d,hd⟩ : ∃ d, e=v+M*d := by
    rcases he with he|he
    · exact ⟨0,by simpa using he⟩
    · exact ⟨1,by simpa using he⟩
  let w := z+2^A.card*M*d
  have hw : w/2^A.card = e := by
    unfold w
    rw [mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),h,hd]
  refine ⟨w,?_,?_⟩
  · intro x hx
    rw [card_insert_of_notMem free]
    rcases mem_insert.mp hx with rfl|hx
    · have hv := a.state
      exact ⟨A.card,by omega,by rw [hw,Nat.mod_eq_of_lt (by omega)]⟩
    · obtain ⟨j,hj,hj'⟩ := s x hx
      exact ⟨j,by omega,(window_eq (Nat.add_mul_mod_self_left z (2^A.card*M) d) hj).trans hj'⟩
  · rw [card_insert_of_notMem free,pow_succ,← Nat.div_div_eq_div_mul,hw]

theorem complete (fuel : ℕ) (a : Walk M A v) (s : Seen M A z) (h : z/2^A.card = v)
    (hf : 2*M ≤ A.card+fuel) :
    ∃ w, w < 2^(2*M)*M ∧ Seen M (range (2*M)) w := by
  induction fuel generalizing A z v with
  | zero =>
    have he := eq_of_subset_of_card_le a.edges (by rw [card_range]; omega)
    subst A
    have hv := a.state
    rw [card_range] at h
    exact ⟨z, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (by rw [h]; exact hv)
      |>.trans_eq (mul_comm _ _), s⟩
  | succ f ih =>
    by_cases dead : v ∈ A
    · have he := a.exhaust dead
      subst A
      have hv := a.state
      rw [card_range] at h
      refine ⟨z,?_,s⟩
      rw [mul_comm,← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),h]
      exact hv
    have edge : ∃ e, (e=v ∨ e=v+M) ∧ e ∉ A ∧ (e=v → v+M ∈ A) := by
      by_cases hs : v+M ∈ A
      · exact ⟨v,Or.inl rfl,dead,fun _ => hs⟩
      · have := a.state
        exact ⟨v+M,Or.inr rfl,hs,by intro; omega⟩
    obtain ⟨e,he,free,pref⟩ := edge
    obtain ⟨w,hw,hw'⟩ := extend a s h he free
    exact ih (a.step he free pref) hw hw' (by rw [card_insert_of_notMem free]; omega)

def Dictionary (h k z : ℕ) : Prop := ∀ a < 2^h, ∃ j ≤ k-h, z/2^j%2^h = a

def length (h : ℕ) := 2^h + (h-1)

theorem universal (h : ℕ) (hh : 0 < h) :
    ∃ z < 2^(length h), Dictionary h (length h) z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨w,hw,hs⟩ := complete (2*2^d) (start (Nat.two_pow_pos d))
    (z:=0) (by simp [Seen]) (by simp) (by simp)
  have hp : 2^(d+1)=2*2^d := by rw [pow_succ,mul_comm]
  refine ⟨w,?_,?_⟩
  · simpa only [length,hp,Nat.succ_sub_one,pow_add] using hw
  · intro a ha
    rw [hp] at ha
    obtain ⟨j,hj,hx⟩ := hs a (mem_range.mpr ha)
    rw [card_range] at hj
    exact ⟨j,by unfold length; rw [hp]; omega, by rwa [hp]⟩

end BinaryDictionary

#print axioms BinaryDictionary.window_eq
#print axioms BinaryDictionary.extend
#print axioms BinaryDictionary.complete
#print axioms BinaryDictionary.universal
