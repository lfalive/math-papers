import SlidingPrime

/-! Interleaved prime and complementary-prime rows. -/
namespace PrimePairSieve.Sparse.Sliding

def column (n z d : ℕ) : ℕ :=
  (z >>> (22*d)) &&& tile 44 n (base 22-1)

def pairAt (t a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a+b = 2*t ∧ a < 32768 ∧ a < small ∧ b < small

def successive (lo n x : ℕ) : Bool :=
  let mask := tile 44 (n-1) (base 44-1)
  (x % base 44 == 2*lo) &&
    (((x >>> 44) &&& mask) == ((x+tile 44 (n-1) 2) &&& mask))

def rowCheck (lo n z : ℕ) : Bool :=
  let p := column n z 0
  let q := column n z 1
  primeCheck n p && primeCheck n q &&
    ((p &&& tile 44 n 32767) == p) && successive lo n (p+q)

variable {lo n z d i x : ℕ}

theorem read_column (z d : ℕ) (hi : i < n) :
    digit 44 (column n z d) i = digit 22 z (2*i+d) := by
  rw [column,digit_and,digit_tile (by decide : 0 < 44)
    (by decide : base 22-1 < base 44) hi,base,Nat.and_two_pow_sub_one_eq_mod]
  change digit (22*2) (z >>> (22*d)) i % base 22 = _
  rw [digit_even 22,digit_drop,add_comm d]

theorem read_mask (x : ℕ) (hi : i < n) :
    digit 44 (x &&& tile 44 n (base 44-1)) i = digit 44 x i := by
  rw [digit_and,digit_tile (by decide : 0 < 44)
    (by decide : base 44-1 < base 44) hi,base,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ _

theorem successive_sound (hc : successive lo n x = true) (hx : Fits 44 n (2*small) x)
    (hi : i < n) : digit 44 x i = 2*(lo+i) := by
  unfold successive at hc
  simp only [Bool.and_eq_true,beq_iff_eq] at hc
  induction i with
  | zero => rw [digit_zero, hc.1, add_zero]
  | succ i ih =>
    have h : i < n-1 := by omega
    have he := congrArg (fun w => digit 44 w i) hc.2
    rw [read_mask _ h,read_mask _ h] at he
    have hmul (j : ℕ) (hj : j ≤ i) :
        digit 44 x j + digit 44 (tile 44 (n-1) 2) j < base 44 := by
      rw [digit_tile (by decide : 0 < 44) (by decide : 2 < base 44) (by omega : j < n-1)]
      exact lt_of_le_of_lt (Nat.add_le_add_right (hx j (by omega)).le _) (by decide)
    rw [digit_add hmul, digit_tile (by decide : 0 < 44) (by decide : 2 < base 44) h,
      ih (by omega),show (44 : ℕ) = 44*1 from rfl, digit_drop,add_comm 1] at he
    omega

theorem rowCheck_sound (hc : rowCheck lo n z = true) (hi : i < n) :
    pairAt (lo+i) (digit 22 z (2*i)) (digit 22 z (2*i+1)) := by
  unfold rowCheck at hc
  simp only [Bool.and_eq_true,beq_iff_eq] at hc
  let p := column n z 0
  let q := column n z 1
  have hp (j : ℕ) (hj : j < n) := primeCheck_sound hc.1.1.1 hj
  have hq (j : ℕ) (hj : j < n) := primeCheck_sound hc.1.1.2 hj
  have add (j : ℕ) (hj : j < n) :
      digit 44 (p+q) j = digit 44 p j + digit 44 q j := by
    apply digit_add
    intro k hk
    exact lt_of_le_of_lt (Nat.add_le_add (hp k (by omega)).2.le (hq k (by omega)).2.le)
      (by decide)
  have fits : Fits 44 n (2*small) (p+q) := by
    intro j hj
    rw [add j hj,two_mul]
    exact Nat.add_lt_add (hp j hj).2 (hq j hj).2
  have ht := successive_sound hc.2 fits hi
  rw [add i hi] at ht
  have bound := digit_clip (by decide : 0 < 44) (by decide : 32767 < base 44)
    hc.1.2 hi
  rw [← read_column z 1 hi]
  have hz := read_column z 0 hi
  rw [add_zero] at hz
  rw [← hz]
  exact ⟨(hp i hi).1,(hq i hi).1,ht,Nat.lt_succ_of_le bound,(hp i hi).2,(hq i hi).2⟩

theorem row_fits (hc : rowCheck lo n z = true) (hi : i < 2*n) :
    digit 22 z i < small := by
  have h := rowCheck_sound hc (show i/2 < n by omega)
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · exact (show 2*(i/2)=i by omega) ▸ h.2.2.2.2.1
  · exact (show 2*(i/2)+1=i by omega) ▸ h.2.2.2.2.2

end PrimePairSieve.Sparse.Sliding
