import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

/-! Integer fields for simultaneous prime and pair-sum checks. -/

namespace PrimePairSieve.Sparse.Sliding

def base (w : ℕ) : ℕ := 2^w
def digit (w x i : ℕ) : ℕ := x / (base w)^i % base w
def ones (w n : ℕ) : ℕ := ((base w)^n-1)/(base w-1)
def tile (w n a : ℕ) : ℕ := a * ones w n
def Fits (w n a x : ℕ) : Prop := ∀ i < n, digit w x i < a

variable {w n a b x y i m : ℕ}

theorem base_pos (w : ℕ) : 0 < base w := Nat.two_pow_pos _

theorem digit_zero (w x : ℕ) : digit w x 0 = x % base w := by
  simp [digit]

theorem digit_succ (w x i : ℕ) : digit w x (i+1) = digit w (x / base w) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

theorem digit_and (w x y i : ℕ) :
    digit w (x &&& y) i = (digit w x i &&& digit w y i) := by
  simp only [digit,base,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem digit_xor (w x y i : ℕ) :
    digit w (x ^^^ y) i = (digit w x i ^^^ digit w y i) := by
  simp only [digit,base,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem digit_drop (w x i j : ℕ) :
    digit w (x >>> (w*j)) i = digit w x (j+i) := by
  rw [digit,digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    pow_add,base,pow_mul]

theorem digit_even (w x i : ℕ) :
    digit (w*2) x i % base w = digit w x (2*i) := by
  have hd : base w ∣ base (w*2) := by
    simp [base,pow_mul,pow_two]
  rw [digit,Nat.mod_mod_of_dvd _ hd,digit,base,base,pow_mul,pow_mul]

theorem rep_mul (hw : 0 < w) (n : ℕ) :
    (base w-1)*ones w n + 1 = (base w)^n := by
  have hb : 1 < base w := Nat.one_lt_two_pow (by omega)
  have hp : 0 < base w-1 := by omega
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have h : (base w-1)*(1+base w*ones w n)+1 = (base w)^(n+1) := by
      rw [pow_succ',← ih]
      calc
        _ = (base w-1)+1 + base w*((base w-1)*ones w n) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega)]; ring
    have hs : ones w (n+1) = 1+base w*ones w n :=
      Nat.div_eq_of_eq_mul_right hp (by omega)
    rw [hs,h]

theorem tile_succ (hw : 0 < w) (n a : ℕ) :
    tile w (n+1) a = a + base w * tile w n a := by
  have hb : 1 < base w := Nat.one_lt_two_pow (by omega)
  have h : ones w (n+1) = 1+base w*ones w n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < base w-1 by omega)
    have h := rep_mul hw (n+1)
    rw [pow_succ',← rep_mul hw n] at h
    calc
      _ = (base w-1) + base w*((base w-1)*ones w n) := by
        apply Nat.add_right_cancel (m:=1)
        rw [h,add_right_comm (base w-1),Nat.sub_add_cancel (by omega)]
        ring
      _ = _ := by ring
  rw [tile,tile,h]
  ring

theorem digit_tile (hw : 0 < w) (ha : a < base w) (hi : i < n) :
    digit w (tile w n a) i = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tile_succ hw]
    cases i with
    | zero => rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (base_pos w),Nat.div_eq_of_lt ha,
        Nat.zero_add,ih (by omega)]

theorem digit_add (h : ∀ j ≤ i, digit w x j + digit w y j < base w) :
    digit w (x+y) i = digit w x i + digit w y i := by
  induction i generalizing x y with
  | zero =>
    have hh := h 0 le_rfl
    simp only [digit_zero] at *
    rw [Nat.add_mod,Nat.mod_eq_of_lt hh]
  | succ i ih =>
    have hh := h 0 (Nat.zero_le _)
    rw [digit_zero,digit_zero] at hh
    have hd : (x+y)/base w = x/base w + y/base w := by
      have he : x+y = (x%base w + y%base w) + base w*(x/base w + y/base w) := by
        rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
      rw [he,Nat.add_mul_div_left _ _ (base_pos w),Nat.div_eq_of_lt hh,Nat.zero_add]
    rw [digit_succ,digit_succ w x,digit_succ w y,hd]
    apply ih
    intro j hj
    rw [← digit_succ,← digit_succ]
    exact h _ (by omega)

theorem digit_mul (h : ∀ j ≤ i, digit w x j * m < base w) :
    digit w (x*m) i = digit w x i * m := by
  induction i generalizing x with
  | zero =>
    have hh := h 0 le_rfl
    simp only [digit_zero] at *
    rw [← Nat.mod_mul_mod _ _ (base w),Nat.mod_eq_of_lt hh]
  | succ i ih =>
    have hh := h 0 (Nat.zero_le _)
    rw [digit_zero] at hh
    have hd : (x*m)/base w = (x/base w)*m := by
      have he : x*m = (x%base w)*m + base w*((x/base w)*m) := by
        rw [← mul_assoc,← add_mul,Nat.mod_add_div]
      rw [he,Nat.add_mul_div_left _ _ (base_pos w),Nat.div_eq_of_lt hh,Nat.zero_add]
    rw [digit_succ,digit_succ w x,hd]
    apply ih
    intro j hj
    rw [← digit_succ]
    exact h _ (by omega)

theorem digit_clip (hw : 0 < w) (a0 : a < base w)
    (h : (x &&& tile w n a) = x) (hi : i < n) : digit w x i ≤ a := by
  have hc := congrArg (fun y => digit w y i) h
  rw [digit_and,digit_tile hw a0 hi] at hc
  exact hc ▸ (show (digit w x i &&& a) ≤ a from Nat.and_le_right)

theorem digit_tag (hw : 0 < w) (a0 : a < base w)
    (h : (x &&& tile w n a) = tile w n a) (hi : i < n) : a ≤ digit w x i := by
  have hc := congrArg (fun y => digit w y i) h
  rw [digit_and,digit_tile hw a0 hi] at hc
  exact hc ▸ (show (digit w x i &&& a) ≤ digit w x i from Nat.and_le_left)

end PrimePairSieve.Sparse.Sliding
