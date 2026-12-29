import SlidingDigits

/-! Trial division on all lanes at once. The inverse is checked for each divisor. -/
namespace PrimePairSieve.Sparse.Sliding

def small : ℕ := 2^20

def invert (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let a := invert d k
    (a * (small + 2 - d*a % small)) % small

def away (n x d : ℕ) : Bool :=
  let u := invert d 5
  let q := (x*u) &&& tile 44 n (small-1)
  let test := q*d + tile 44 n (2^30-small)
  let marker := tile 44 n (2^30)
  decide (u < small) && (d*u % small == 1) && ((test &&& marker) == marker)

def primeCheck (n x : ℕ) : Bool :=
  ((x &&& tile 44 n (small-1)) == x) &&
  ((x &&& tile 44 n 1) == tile 44 n 1) &&
  (((x+tile 44 n (2^20-2)) &&& tile 44 n small) == tile 44 n small) &&
  (List.range 511).all (fun j => away n x (2*j+3))

variable {n x d i : ℕ}

theorem away_sound (hx : Fits 44 n small x) (hd : 2 ≤ d) (hu : d < 1024)
    (h : away n x d = true) (hi : i < n) : ¬d ∣ digit 44 x i := by
  unfold away at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  let u := invert d 5
  let q := x*u &&& tile 44 n (small-1)
  have u0 : u < small := of_decide_eq_true h.1.1
  have u1 : d*u % small = 1 := h.1.2
  have hq (j : ℕ) (hj : j < n) :
      digit 44 q j = digit 44 x j * u % small := by
    rw [show q = _ from rfl,digit_and,digit_tile (by decide : 0 < 44)
      (by decide : small - 1 < base 44) hj]
    have he : digit 44 (x*u) j = digit 44 x j * u := by
      apply digit_mul
      intro k hk
      have hk' := hx k (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul hk'.le u0.le) (by decide)
    rw [he,small,Nat.and_two_pow_sub_one_eq_mod]
  have hqd (j : ℕ) (hj : j < n) : digit 44 q j < small := by
    rw [hq j hj]
    exact Nat.mod_lt _ (by decide)
  have hmul (j : ℕ) (hj : j < n) : digit 44 (q*d) j = digit 44 q j * d := by
    apply digit_mul
    intro k hk
    exact lt_of_le_of_lt (Nat.mul_le_mul (hqd k (by omega)).le hu.le) (by decide)
  have tag := digit_tag (by decide : 0 < 44) (by decide : 2^30 < base 44) h.2 hi
  have hadd (j : ℕ) (hj : j ≤ i) :
      digit 44 (q*d) j + digit 44 (tile 44 n (2^30-small)) j < base 44 := by
    rw [hmul j (by omega),digit_tile (by decide : 0 < 44)
      (by decide : 2^30 - small < base 44) (by omega : j < n)]
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul (hqd j (by omega)).le hu.le) _)
      (by decide)
  rw [digit_add hadd,hmul i hi,hq i hi,digit_tile (by decide : 0 < 44)
    (by decide : 2^30 - small < base 44) hi] at tag
  rintro ⟨v,hv⟩
  have low := hx i hi
  have hvlt : v < small := by
    have hpos : 0 < d := by omega
    have hle := Nat.le_mul_of_pos_left v hpos
    omega
  have hc : digit 44 x i * u % small = v := by
    rw [hv,mul_comm d v,mul_assoc,← Nat.mul_mod_mod v,u1,mul_one,Nat.mod_eq_of_lt hvlt]
  rw [hc,mul_comm v,← hv] at tag
  unfold small at *
  omega

theorem primeCheck_sound (h : primeCheck n x = true) (hi : i < n) :
    (digit 44 x i).Prime ∧ digit 44 x i < small := by
  unfold primeCheck at h
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hx : Fits 44 n small x := by
    intro j hj
    have hclip := digit_clip (by decide : 0 < 44) (by decide : small-1 < base 44)
      h.1.1.1 hj
    unfold small at *
    omega
  have odd := congrArg (fun z => digit 44 z i) h.1.1.2
  rw [digit_and,digit_tile (by decide : 0 < 44) (by decide : 1 < base 44) hi,
    Nat.and_one_is_mod] at odd
  have low := digit_tag (by decide : 0 < 44) (by decide : small < base 44) h.1.2 hi
  have hc (j : ℕ) (hj : j ≤ i) :
      digit 44 x j + digit 44 (tile 44 n (2^20-2)) j < base 44 := by
    rw [digit_tile (by decide : 0 < 44) (by decide : 2^20-2 < base 44)
      (by omega : j < n)]
    exact lt_of_le_of_lt (Nat.add_le_add_right (hx j (by omega)).le _) (by decide)
  rw [digit_add hc,digit_tile (by decide : 0 < 44) (by decide : 2^20-2 < base 44) hi] at low
  have hlow : 2 ≤ digit 44 x i := by unfold small at low; omega
  refine ⟨?_,hx i hi⟩
  let a := digit 44 x i
  by_contra hn
  have ha : 0 < a := lt_of_lt_of_le (by decide : 0 < 2) hlow
  have h2 := (Nat.minFac_prime (show a ≠ 1 by change 2 ≤ a at hlow; omega)).two_le
  have h3 : a.minFac < 1024 := by
    by_contra! hbad
    have h4 := Nat.minFac_sq_le_self ha hn
    have h5 := Nat.pow_le_pow_left hbad 2
    have h6 : a < 2^20 := hx i hi
    omega
  have hdiv := Nat.minFac_dvd a
  have hk : a.minFac % 2 = 1 := by
    by_contra hk
    have dvd : 2 ∣ a.minFac := Nat.dvd_of_mod_eq_zero (by omega)
    have hh := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dvd hdiv)
    change a % 2 = 1 at odd
    omega
  have he : a.minFac = 2 * ((a.minFac - 3)/2) + 3 := by omega
  have hj := h.2 ((a.minFac - 3)/2) (List.mem_range.mpr (by omega))
  rw [← he] at hj
  exact away_sound hx h2 h3 hj hi hdiv

end PrimePairSieve.Sparse.Sliding
