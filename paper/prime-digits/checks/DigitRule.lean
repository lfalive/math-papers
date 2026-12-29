import Mathlib

namespace DigitRows

/-- Digits are numbered from zero. -/
def digit (b i x : ℕ) := x / b^i % b

def period (b C i : ℕ) := b^(C*(i+1))
def early (b D i n : ℕ) : Prop := n < b^(D*(i+1))

instance (b D i n : ℕ) : Decidable (early b D i n) :=
  inferInstanceAs (Decidable (n < b^(D*(i+1))))

def first (A b C i n : ℕ) := A + (n-A)%period b C i

theorem earliest {A b C i n : ℕ} (h : A ≤ n) :
    first A b C i n ≤ n := by
  unfold first
  have := Nat.mod_le (n-A) (period b C i)
  omega

theorem early_self {A b C D i n : ℕ} (hb : 1 < b) (h : A ≤ n)
    (hd : D ≤ C) (he : early b D i n) : first A b C i n = n := by
  have hr : n-A < period b C i := lt_of_le_of_lt (Nat.sub_le n A)
    (he.trans_le (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.mul_le_mul_right (i+1) hd)))
  rw [first, Nat.mod_eq_of_lt hr, Nat.add_sub_of_le h]

theorem same_first {A b C n m i j : ℕ} (hn : A ≤ n) (hm : A ≤ m) (hi : i < j)
    (he : n ≡ m [MOD b^(C*j)]) :
    first A b C i n = first A b C i m := by
  have hd : period b C i ∣ b^(C*j) := Nat.pow_dvd_pow b (Nat.mul_le_mul_left C hi)
  have hh := (he.of_dvd hd).sub_right hn hm
  exact congrArg (A + ·) (show (n-A)%period b C i = (m-A)%period b C i from hh)

abbrev Table := ℕ → ℕ → ℕ

def requested (A b C D : ℕ) (tab : Table) (f : ℕ → ℕ) (i n : ℕ) : ℕ :=
  let a := first A b C i n
  if early b D i a then digit b i (f a) else tab i a

def Assigned (A b C D : ℕ) (tab : Table) (f : ℕ → ℕ) : Prop :=
  ∀ n, A ≤ n → ∀ i, ¬early b D i n →
    digit b i (f n) = requested A b C D tab f i n

variable {A b C D : ℕ} {tab : Table} {f : ℕ → ℕ}

theorem Assigned.allDigits (h : Assigned A b C D tab f)
    (hb : 1 < b) (hd : D ≤ C) (n i : ℕ) (hn : A ≤ n) :
    digit b i (f n) = requested A b C D tab f i n := by
  by_cases he : early b D i n
  · simp [requested, early_self hb hn hd he, he]
  exact h n hn i he

theorem assemble (b x y j : ℕ) (hd : ∀ i < j, digit b i x = digit b i y) :
    x ≡ y [MOD b^j] := by
  induction j with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    have hj := hd j (by omega)
    have he := ih (fun i hi => hd i (by omega))
    unfold Nat.ModEq at *
    unfold digit at hj
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, he, hj]

theorem Assigned.coherent (h : Assigned A b C D tab f)
    (hb : 1 < b) (hd : D ≤ C) {n m j : ℕ} (hn : A ≤ n) (hm : A ≤ m)
    (he : n ≡ m [MOD b^(C*j)]) : f n ≡ f m [MOD b^j] := by
  apply assemble
  intro i hi
  rw [h.allDigits hb hd n i hn, h.allDigits hb hd m i hm]
  simp only [requested, same_first hn hm hi he]

end DigitRows
#print axioms DigitRows.early_self
#print axioms DigitRows.same_first
#print axioms DigitRows.Assigned.coherent
