import WdBatch

/-! Periodic binary masks. The repeated shifts adapt PrimeBands.stripe
and the finite-sieve masks used in EightSieve. -/
namespace BinaryDictionary

def ones (n : ℕ) := (1 <<< n) - 1

def repeatBits (d seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | r+1 =>
    let y := repeatBits d seed r
    y ||| (y <<< (d <<< r))

theorem ones_bit {n i : ℕ} : (ones n).testBit i = true ↔ i<n := by
  rw [ones,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem repeat_hit {d r j : ℕ} (hj : j < 2^r) :
    (repeatBits d 1 r).testBit (d*j) = true := by
  induction r generalizing j with
  | zero => simp [show j=0 by simpa using hj,repeatBits]
  | succ r ih =>
    rw [repeatBits,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : j<2^r
    · exact Or.inl (ih h)
    right
    rw [pow_succ] at hj
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Bool.and_eq_true,decide_eq_true_eq,←Nat.mul_sub]
    exact ⟨Nat.mul_le_mul_left d (by omega),ih (by omega)⟩

theorem repeat_only {d r i seed : ℕ} (h : (repeatBits d seed r).testBit i = true) :
    ∃ b q, seed.testBit b = true ∧ i = b+d*q := by
  induction r generalizing i with
  | zero => exact ⟨i,0,h,by simp⟩
  | succ r ih =>
    rw [repeatBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨b,q,hb,hq⟩ := ih h.2
    exact ⟨b,q+2^r,hb,by rw [mul_add]; omega⟩

def tile (k h w j : ℕ) :=
  repeatBits (2^j * 2^h) (ones (2^j)) (k-(h+j)) <<< (2^j*w)

def occurs (k h w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => occurs k h w j ||| tile k h w j

def every (k h : ℕ) : ℕ → ℕ
  | 0 => ones (2^k)
  | w+1 => every k h w &&& occurs k h w (k-h)

theorem tile_ok {k h w j i : ℕ} (hw : w < 2^h)
    (hi : (tile k h w j).testBit i = true) : (2*i+1)/2^(j+1)%2^h = w := by
  rw [tile,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
  obtain ⟨b,q,hb,hq⟩ := repeat_only hi.2
  have he : i = b+2^j*(w+2^h*q) := by
    rw [mul_add,←mul_assoc]
    omega
  have hd : 2^(j+1)=2*2^j := by rw [pow_succ,mul_comm]
  rw [hd,←Nat.div_div_eq_div_mul,show (2*i+1)/2=i by omega,he,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (ones_bit.mp hb),zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]

theorem occurs_ok {k h w s i : ℕ} (hi : (occurs k h w s).testBit i = true) :
    ∃ j < s, (tile k h w j).testBit i = true := by
  induction s with
  | zero => simp [occurs] at hi
  | succ s ih =>
    rw [occurs,Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with hi|hi
    · obtain ⟨j,hj,h⟩ := ih hi
      exact ⟨j,by omega,h⟩
    · exact ⟨s,by omega,hi⟩

theorem every_word {k h i w t : ℕ} (hw : w<t) (hi : (every k h t).testBit i = true) :
    (occurs k h w (k-h)).testBit i = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [every,Nat.testBit_and,Bool.and_eq_true] at hi
    rcases lt_or_eq_of_le (show w≤t by omega) with h|h
    · exact ih h hi.1
    · exact h.symm ▸ hi.2

theorem every_ok {k h i : ℕ} (hi : (every k h (2^h)).testBit i = true) :
    Dictionary h k (2*i+1) := by
  intro w hw
  obtain ⟨j,hj,he⟩ := occurs_ok (every_word hw hi)
  exact ⟨j+1,hj,tile_ok hw he⟩

end BinaryDictionary

#print axioms BinaryDictionary.ones_bit
#print axioms BinaryDictionary.repeat_hit
#print axioms BinaryDictionary.repeat_only
#print axioms BinaryDictionary.tile_ok
#print axioms BinaryDictionary.occurs_ok
#print axioms BinaryDictionary.every_word
#print axioms BinaryDictionary.every_ok
