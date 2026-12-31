import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/- The stripe lemmas follow PrimeBands.lean and the packing and primality
   lemmas follow PackedSieve.lean. -/
namespace FiveColours.Sieve
open Finset

def stripe (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 =>
    let a := stripe d r
    a ||| (a <<< (d <<< r))

def depth (d : ℕ) := Nat.log2 (1048620/d) + 1

lemma stripe_mem {d r k : ℕ} (h : k < 2^r) :
    (stripe d r).testBit (d*k) = true := by
  induction r generalizing k with
  | zero => simp [show k=0 by simpa using h,stripe]
  | succ r ih =>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true]
    by_cases ht : k < 2^r
    · exact Or.inl (ih ht)
    rw [pow_succ] at h
    right
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Bool.and_eq_true,decide_eq_true_eq,← Nat.mul_sub]
    exact ⟨Nat.mul_le_mul_left d (by omega),ih (by omega)⟩

lemma stripe_only {d r k : ℕ} (h : (stripe d r).testBit k = true) : d ∣ k := by
  induction r generalizing k with
  | zero =>
    rw [stripe,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    simp [h]
  | succ r ih =>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Bool.and_eq_true,decide_eq_true_eq] at h
    have hd := dvd_add (ih h.2) (dvd_mul_right d (2^r))
    rwa [Nat.sub_add_cancel h.1] at hd

def packed (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, 2^(21*i)*f i

lemma packed_next (n : ℕ) (f : ℕ → ℕ) :
    packed (n+1) f = 2^21*packed n (fun i => f (i+1))+f 0 := by
  simp only [packed,sum_range_succ',Nat.mul_zero,pow_zero,one_mul,mul_sum]
  apply congrArg (· + f 0)
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_succ,pow_add]
  ring

lemma packed_bit {f : ℕ → ℕ} (hf : ∀ i, f i < 2^21) (n m : ℕ) {j : ℕ} (hj : j < 21) :
    (packed n f).testBit (21*m+j) = (if m<n then f m else 0).testBit j := by
  induction n generalizing f m with
  | zero => simp [packed]
  | succ n ih =>
    rw [packed_next,Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases m with
    | zero => simp [hj]
    | succ m =>
      rw [ite_eq_right (by omega),show 21*(m+1)+j-21=21*m+j by omega]
      simp only [Nat.succ_lt_succ_iff]
      exact ih (fun i => hf (i+1)) m

lemma stripe_as_sum (t : ℕ) : stripe 21 t = packed (2^t) (fun _ => 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨m,j,hj,rfl⟩ : ∃ m j, j < 21 ∧ i = 21*m+j :=
    ⟨i/21,i%21,by omega,by omega⟩
  rw [packed_bit (by intro;decide) _ _ hj]
  by_cases h : j=0
  · subst j
    by_cases ht : m<2^t
    · simp [ht,stripe_mem ht]
    rw [ite_eq_right ht,Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro hh
    have hu : ∀ u x : ℕ, (stripe 21 u).testBit x = true → x < 21*2^u := by
      intro u x hx
      induction u generalizing x with
      | zero =>
        rw [stripe,Nat.testBit_one_eq_true_iff_self_eq_zero] at hx
        simp [hx]
      | succ u ih =>
        rw [stripe,Nat.testBit_or,Bool.or_eq_true] at hx
        rw [pow_succ]
        rcases hx with hx|hx
        · have := ih x hx
          omega
        rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Bool.and_eq_true] at hx
        have := ih _ hx.2
        omega
    have := hu _ _ hh
    omega
  have he : (stripe 21 t).testBit (21*m+j) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have := stripe_only hh
    omega
  rw [he]
  symm
  split
  · exact Bool.eq_false_iff.mpr (fun hh => h (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh))
  exact Nat.zero_testBit _

def polynomial (P : Finset ℕ) := ∑ p ∈ P, 2^(21*p)

def rows (P Q : Finset ℕ) (m : ℕ) := P.filter fun p => ∃ q ∈ Q, p+q=m

lemma product_coeff {P Q : Finset ℕ} {n : ℕ} (h : ∀ p ∈ P, ∀ q ∈ Q, p+q<n)
    {p : ℕ} (hp : p ∈ P) :
    (∑ q ∈ Q, 2^(21*p)*2^(21*q)) =
      ∑ m ∈ range n, if p ∈ rows P Q m then 2^(21*m) else 0 := by
  have he : (range n).filter (fun m => p ∈ rows P Q m) = Q.image (fun q => p+q) := by
    ext m
    simp only [mem_filter,mem_range,rows,hp,mem_image,true_and]
    exact ⟨fun t => t.2,fun t => ⟨by obtain ⟨q,hq,rfl⟩ := t;exact h _ hp _ hq,t⟩⟩
  rw [← sum_filter,he,sum_image (by intro a ha b hb hh;exact Nat.add_left_cancel hh)]
  apply sum_congr rfl
  intro q _
  rw [mul_add,pow_add]

lemma convolution {P Q : Finset ℕ} {n : ℕ} (h : ∀ p ∈ P, ∀ q ∈ Q, p+q<n) :
    polynomial P * polynomial Q = ∑ m ∈ range n, 2^(21*m)*(rows P Q m).card := by
  unfold polynomial
  rw [sum_mul_sum,sum_congr rfl (fun _ hp => product_coeff h hp),sum_comm]
  apply sum_congr rfl
  intro m _
  rw [← sum_filter,sum_const,smul_eq_mul]
  have he : P.filter (fun p => p ∈ rows P Q m) = rows P Q m :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [he,mul_comm]

def sieveFlag (d : ℕ) : Bool := (d ≤ 32) || (Nat.gcd d (Nat.factorial 32) == 1)

def wideSieve : ℕ → ℕ
  | 0 => stripe 21 10
  | d+1 => if sieveFlag (d+2) then
      wideSieve d ||| stripe (21*(d+2)) (depth (d+2)) else wideSieve d

def wideMask := stripe 21 20 ^^^ (stripe 21 20 &&& wideSieve 1023)

lemma prime_flag {p : ℕ} (hp : Nat.Prime p) : sieveFlag p = true := by
  by_cases h : p ≤ 32
  · simp [sieveFlag,h]
  have hn : ¬p ∣ Nat.factorial 32 := fun hh => h ((hp.dvd_factorial).mp hh)
  have he : Nat.gcd p (Nat.factorial 32) = 1 := (hp.coprime_iff_not_dvd.mpr hn)
  simp [sieveFlag,he]

lemma wide_covers {D p n : ℕ} (hn : n < 1048620) (hp : p.Prime) (hu : p ≤ D+1)
    (hd : p ∣ n) : (wideSieve D).testBit (21*n) = true := by
  have hl := hp.two_le
  induction D with
  | zero => omega
  | succ D ih =>
    rw [wideSieve]
    by_cases ht : p = D+2
    · rw [← ht,ite_eq_left (prime_flag hp),Nat.testBit_or,Bool.or_eq_true]
      right
      obtain ⟨k,rfl⟩ := hd
      rw [← mul_assoc]
      apply stripe_mem
      rw [depth,Nat.log2_eq_log_two]
      apply lt_of_le_of_lt _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (1048620/p))
      exact (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [Nat.mul_comm];omega)
    split
    · rw [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl (ih (by omega))
    exact ih (by omega)

lemma wide_small {n : ℕ} (hn : n < 1024) (D : ℕ) : (wideSieve D).testBit (21*n) = true := by
  induction D with
  | zero => exact stripe_mem (show n < 2^10 from hn)
  | succ D ih =>
    rw [wideSieve]
    split
    · rw [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl ih
    exact ih

def sieved : Finset ℕ := (range (2^20)).filter (fun i => wideMask.testBit (21*i))

theorem sieved_prime {p : ℕ} (h : p ∈ sieved) : 1024 ≤ p ∧ p < 1048576 ∧ Nat.Prime p := by
  obtain ⟨hr,hb⟩ := mem_filter.mp h
  have hu : p < 1048576 := mem_range.mp hr
  have hn : (wideSieve 1023).testBit (21*p) ≠ true := by
    intro hh
    rw [wideMask,Nat.testBit_xor,Nat.testBit_and,stripe_mem (mem_range.mp hr),hh] at hb
    exact Bool.false_ne_true hb
  have hl : 1024 ≤ p := le_of_not_gt (fun h => hn (wide_small h _))
  refine ⟨hl,hu,?_⟩
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega,fun d hd hs hdv => ?_⟩
  have ht := Nat.sqrt_lt.mpr (show p < 1025*1025 by omega)
  have hx := Nat.minFac_le (show 0 < d by omega)
  exact hn (wide_covers (by omega) (Nat.minFac_prime (by omega : d ≠ 1))
    (by omega) (dvd_trans (Nat.minFac_dvd d) hdv))

lemma packed_polynomial (n z : ℕ) :
    polynomial ((range n).filter (fun i => z.testBit (21*i))) =
      packed n (fun i => (z.testBit (21*i)).toNat) := by
  rw [polynomial,sum_filter,packed]
  apply sum_congr rfl
  intro i _
  cases z.testBit (21*i) <;> simp

lemma stripe_support (t z : ℕ)
    (h : ∀ i, (stripe 21 t).testBit i = false → z.testBit i = false) :
    z = polynomial ((range (2^t)).filter (fun i => z.testBit (21*i))) := by
  rw [packed_polynomial]
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨m,j,hj,rfl⟩ : ∃ m j, j < 21 ∧ i = 21*m+j :=
    ⟨i/21,i%21,by omega,by omega⟩
  rw [packed_bit (by intro k; cases z.testBit (21*k) <;> decide) _ _ hj]
  by_cases ht : m < 2^t
  · rw [ite_eq_left ht,Nat.testBit_bool_toNat]
    by_cases he : j = 0
    · simp [he]
    rw [decide_eq_false he,Bool.false_and]
    apply h
    exact Bool.eq_false_iff.mpr (fun hh => by have := stripe_only hh;omega)
  rw [ite_eq_right ht,Nat.zero_testBit]
  apply h
  rw [stripe_as_sum,packed_bit (by intro;decide) _ _ hj,ite_eq_right ht,Nat.zero_testBit]

theorem mask_identity : wideMask = polynomial sieved := by
  apply stripe_support
  intro i hi
  rw [wideMask,Nat.testBit_xor,Nat.testBit_and,hi]
  rfl

lemma padded_identity {P Q : Finset ℕ} (h : ∀ p ∈ P, p < 2^20) (g : ∀ q ∈ Q, q < 2^20) (d : ℕ) :
    polynomial P * polynomial Q + stripe 21 21 * d =
      packed (2^21) (fun m => (rows P Q m).card+d) := by
  have ht : ∀ p ∈ P, ∀ q ∈ Q, p+q<2^21 := by
    intro p hp q hq
    have := h p hp
    have := g q hq
    omega
  rw [convolution ht,stripe_as_sum,packed,sum_mul,packed,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [mul_one,mul_add]

#print axioms sieved_prime
#print axioms mask_identity
#print axioms padded_identity

end FiveColours.Sieve
