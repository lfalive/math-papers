import ColourThreshold

namespace FiveColours.Sieve
open Finset

def small (k i j : ℕ) :=
  (range (2^20)).filter (fun p => (smallMask k i j).testBit (21*p))

lemma small_identity (k i j : ℕ) : smallMask k i j = polynomial (small k i j) := by
  apply stripe_support
  intro m hm
  rw [smallMask,Nat.testBit_and,Nat.testBit_and,wideMask,Nat.testBit_xor,
      Nat.testBit_and,hm]
  rfl

lemma modStripe_only {r p : ℕ} (hr : r < 5) (hp : (modStripe r).testBit (21*p) = true) :
    p%5=r := by
  rw [modStripe,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hp
  have := stripe_only hp.2
  omega

lemma small_prime {k i j p : ℕ} (hi : i<5) (hj : j<5) (h : p ∈ small k i j) :
    p.Prime ∧ 2*p < 2^k ∧ (p%5=i ∨ p%5=j) := by
  obtain ⟨hp,hb⟩ := mem_filter.mp h
  rw [smallMask,Nat.testBit_and,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,
      Bool.and_eq_true,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hb
  exact ⟨(sieved_prime (mem_filter.mpr ⟨hp,hb.1.1⟩)).2.2,by omega,
    hb.2.imp (modStripe_only hi) (modStripe_only hj)⟩

lemma selected {k n : ℕ} (hk : 16 ≤ k) (hk' : k < 20) (hl : 2^k ≤ n)
    (hu : n < 2*2^k) (he : Even n) :
    (slots k (n%5)).testBit (21*n) = true := by
  have h1 : 2^k = 2*2^(k-1) := by
    conv => lhs; rw [← Nat.succ_pred_eq_of_pos (show 0<k by omega),pow_succ]
    rw [Nat.pred_eq_sub_one,mul_comm]
  have h2 : 2^k ≤ 2^19 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨a,ha⟩ := he
  rw [slots,Nat.testBit_and,modStripe,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
  refine ⟨⟨by omega,?_⟩,by omega,?_⟩
  · rw [show 21*n-21*2^k=42*(a-2^(k-1)) by omega]
    exact stripe_mem (by omega)
  rw [show 21*n-21*(n%5)=105*(n/5) by omega]
  exact stripe_mem (by omega)

lemma read_digit {k n i j d : ℕ} (hk' : k < 20)
    (hu : n < 2*2^k) (hd : 0 < d ∧ d ≤ 1048576)
    {M : ℕ} (hb : M.testBit (21*n) = true)
    (ht : ((smallMask k i j * wideMask + stripe 21 21 * (1048576-d)) >>> 20)
      &&& M = M) : d ≤ (rows (small k i j) sieved n).card := by
  have h2 : 2^k ≤ 2^19 := Nat.pow_le_pow_right (by decide) (by omega)
  have hv := congrArg (fun b : ℕ => b.testBit (21*n)) ht
  change ( _ &&& M).testBit (21*n) = _ at hv
  rw [Nat.testBit_and,Nat.testBit_shiftRight,hb,Bool.and_true] at hv
  have hP : ∀ p ∈ small k i j, p < 2^20 := fun _ h => mem_range.mp (mem_filter.mp h).1
  have hQ : ∀ q ∈ sieved, q < 2^20 := fun _ h => (sieved_prime h).2.1
  have hm : ∀ m, (rows (small k i j) sieved m).card + (1048576-d) < 2^21 := by
    intro m
    have hr : (rows (small k i j) sieved m).card ≤ (small k i j).card := card_filter_le _ _
    have hc' : (small k i j).card ≤ 1048576 := (card_filter_le _ _).trans_eq (card_range (2^20))
    omega
  rw [small_identity,mask_identity,padded_identity hP hQ,Nat.add_comm 20,packed_bit hm _ _ (by decide),
      ite_eq_left (by omega)] at hv
  by_contra! hlt
  rw [Nat.testBit_lt_two_pow (by omega)] at hv
  contradiction


lemma count_lower {k n i j : ℕ} (hk : 16 ≤ k) (hk' : k < 20) (hl : 2^k ≤ n)
    (hu : n < 2*2^k) (he : Even n) (hc : n%5=(i+j)%5)
    (ht : countCheck k i j = true) :
    cap k i j ≤ (rows (small k i j) sieved n).card := by
  have hb := selected hk hk' hl hu he
  rw [hc] at hb
  have hd : 0 < cap k i j ∧ cap k i j ≤ 1048576 := by
    unfold cap
    split_ifs <;> decide
  exact read_digit hk' hu hd hb (beq_iff_eq.mp ht)

lemma count_extra {n : ℕ} (hl : 2^18 ≤ n)
    (hu : n < 2*2^18) (he : Even n) (hc : n%5=3) (hn : n ∉ misses)
    (ht : extraCheck = true) :
    366 ≤ (rows (small 18 4 4) sieved n).card := by
  have hb := selected (by decide) (by decide) hl hu he
  rw [hc] at hb
  have hm : ((slots 18 3) ^^^ cut).testBit (21*n)=true := by
    simp only [misses,Finset.mem_insert,Finset.mem_singleton] at hn
    have bit (m : ℕ) (h : n ≠ m) : (1 <<< (21*m)).testBit (21*n)=false := by
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
      simp [show 21*m ≠ 21*n by omega]
    rw [Nat.testBit_xor,hb,cut,Nat.testBit_or,Nat.testBit_or,bit _ (by omega),
      bit _ (by omega),bit _ (by omega)]
    rfl
  exact read_digit (by decide) hu (by decide) hm (beq_iff_eq.mp ht)

#print axioms read_digit
#print axioms count_extra
#print axioms small_identity
#print axioms small_prime
#print axioms selected
#print axioms count_lower
end FiveColours.Sieve
