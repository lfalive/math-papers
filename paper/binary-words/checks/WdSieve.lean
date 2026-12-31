import WdTiles
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log

/-! An odd-index mask only has to be a subset of the primes.
See EightSieve and TallSieve for the prior small-divisor reduction. -/
namespace BinaryDictionary

def multiple (k j : ℕ) :=
  let d := 2*j+3
  if d ≤ 64 || Nat.gcd d (Nat.factorial 64) == 1 then
    repeatBits d 1 (Nat.log2 (2^k/d)+1) <<< (j+1) else 0

def forbidden (k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => forbidden k a t ||| multiple k (a+t)

def clear (k m a t : ℕ) : Bool := (m &&& forbidden k a t) == 0

def listed (k h m : ℕ) : Bool :=
  (m &&& every k h (2^h) == m) && (m &&& ones (2^k) == m) && (m &&& 1 == 0)

theorem flag {p : ℕ} (hp : p.Prime) :
    (p ≤ 64 || Nat.gcd p (Nat.factorial 64) == 1) = true := by
  by_cases h : p ≤ 64
  · simp [h]
  have hn : ¬p ∣ Nat.factorial 64 := fun hh => h ((hp.dvd_factorial).mp hh)
  simp [hp.coprime_iff_not_dvd.mpr hn]

theorem hit_prime {k i p : ℕ} (hi : i < 2^k) (hp : p.Prime) (hd : p ∣ 2*i+1) :
    ∃ j, p=2*j+3 ∧ (multiple k j).testBit i = true := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd p ∧ Odd v := Nat.odd_mul.mp (hv ▸ (show Odd (2*i+1) from ⟨i,rfl⟩))
  obtain ⟨j,hj⟩ := ho.1
  obtain ⟨u,hu⟩ := ho.2
  have := hp.two_le
  have he : p=2*(j-1)+3 := by omega
  rw [hu,mul_add,mul_one,← mul_assoc,mul_comm p 2,mul_assoc] at hv
  refine ⟨j-1,he,?_⟩
  rw [multiple,← he,ite_eq_left (flag hp),Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  rw [show i-(j-1+1)=p*u by omega]
  apply repeat_hit
  rw [Nat.log2_eq_log_two]
  exact lt_of_le_of_lt ((Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm];omega))
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

theorem hit_range {k j i a t : ℕ} (hl : a ≤ j) (hh : j < a+t)
    (h : (multiple k j).testBit i = true) :
    (forbidden k a t).testBit i = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [forbidden,Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_eq_of_le (show j≤a+t by omega) with he|he
    · exact Or.inl (ih he)
    · exact Or.inr (he ▸ h)

theorem clear_bit {k j i m a t : ℕ} (h : clear k m a t = true)
    (hl : a ≤ j) (hh : j < a+t) (hi : m.testBit i = true) :
    (multiple k j).testBit i = false := by
  rw [clear,beq_iff_eq] at h
  have he := congrArg (fun x : ℕ => x.testBit i) h
  simp only [Nat.testBit_and,hi,Bool.true_and,Nat.zero_testBit] at he
  exact Bool.eq_false_iff.mpr fun hf => Bool.false_ne_true (he.symm.trans (hit_range hl hh hf))

theorem listed_bit {k h m i : ℕ} (hm : listed k h m = true) (hi : m.testBit i = true) :
    0 < i ∧ i < 2^k ∧ Dictionary h k (2*i+1) := by
  simp only [listed,Bool.and_eq_true,beq_iff_eq] at hm
  have he := congrArg (fun x : ℕ => x.testBit i) hm.1.1
  have hf := congrArg (fun x : ℕ => x.testBit i) hm.1.2
  have hg := congrArg (fun x : ℕ => x.testBit i) hm.2
  simp only [Nat.testBit_and,hi,Bool.true_and,Nat.zero_testBit] at he hf hg
  refine ⟨?_,ones_bit.mp hf,every_ok he⟩
  by_contra! h
  have hz := Nat.eq_zero_of_le_zero h
  rw [hz] at hg
  contradiction

def Table (k h m : ℕ) : Prop :=
  ∀ i : ℕ, m.testBit i = true → (2*i+1).Prime ∧ Dictionary h k (2*i+1)

theorem table {k h m a t : ℕ} (ht : 0<t) (hb : 2*2^k ≤ (2*(t*a)+1)^2)
    (hm : listed k h m = true)
    (hs : ∀ j < a, clear k m (t*j) t = true) : Table k h m := by
  intro i hi
  obtain ⟨h0,h1,h2⟩ := listed_bit hm hi
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩,h2⟩
  intro d hd hsqrt hdv
  rw [sq] at hb
  have hl := Nat.sqrt_lt.mpr (show 2*i+1 < (2*(t*a)+1)*(2*(t*a)+1) by omega)
  have hp := Nat.minFac_prime (by omega : d ≠ 1)
  have he := Nat.minFac_le (show 0 < d by omega)
  obtain ⟨j,hj,hf⟩ := hit_prime h1 hp (dvd_trans (Nat.minFac_dvd d) hdv)
  have ha : j/t<a := (Nat.div_lt_iff_lt_mul ht).mpr (by rw [mul_comm]; omega)
  have := Nat.mod_add_div j t
  have := Nat.mod_lt j ht
  exact Bool.false_ne_true ((clear_bit (hs _ ha) (j:=j) (by omega) (by omega) hi).symm.trans hf)

end BinaryDictionary

#print axioms BinaryDictionary.flag
#print axioms BinaryDictionary.hit_prime
#print axioms BinaryDictionary.hit_range
#print axioms BinaryDictionary.clear_bit
#print axioms BinaryDictionary.listed_bit
#print axioms BinaryDictionary.table
