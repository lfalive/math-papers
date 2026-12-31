import WdSieve

open Finset
namespace BinaryDictionary

/-- An index contributes only after both the interval test and the
membership test. No ordering or completeness is required of the list. -/
def bandShift (k m i : ℕ) :=
  if 2^k/4 ≤ 2*i+1 ∧ 2*i+1 < 2^k/2 ∧ m.testBit i = true then m <<< i else 0

def sumMask (k m : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::xs => bandShift k m i ||| sumMask k m xs

def covered (k m : ℕ) (I : List ℕ) :=
  ((sumMask k m I >>> (2^k/2-1)) &&& ones (2^k/2)) == ones (2^k/2)

theorem decode_mask {k m t : ℕ} {I : List ℕ} (ht : (sumMask k m I).testBit t = true) :
    ∃ i j, t=i+j ∧ 2*i+1 ∈ Ico (2^k/4) (2^k/2) ∧
       m.testBit i = true ∧ m.testBit j = true := by
  induction I with
  | nil => simp [sumMask] at ht
  | cons i xs ih =>
    rw [sumMask,Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ht|ht
    · unfold bandShift at ht
      split at ht
      · rename_i h
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
        exact ⟨i,t-i,by omega,mem_Ico.mpr ⟨h.1,h.2.1⟩,h.2.2,ht.2⟩
      · simp at ht
    · exact ih ht

theorem certified {k h m : ℕ} {I : List ℕ} (hk : 1 ≤ k) (hm : Table k h m)
    (hc : covered k m I = true) {n : ℕ} (hl : 2^k ≤ n) (hu : n<2*2^k) (he : Even n) :
    Pair PrimePair k n h := by
  obtain ⟨u,h⟩ := he
  have h2 : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have hpar : 2^k%2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)
  rw [covered,beq_iff_eq] at hc
  have hh := congrArg (fun x : ℕ => x.testBit (u-2^k/2)) hc
  have ht := ones_bit.mpr (show u-2^k/2 < 2^k/2 by omega)
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,ht,Bool.and_true] at hh
  obtain ⟨i,j,he,hi,hp,hq⟩ := decode_mask hh
  have hd : n-(2*i+1) = 2*j+1 := by omega
  refine ⟨2*i+1,hi,?_⟩
  rw [hd]
  exact ⟨⟨(hm _ hp).1,(hm _ hq).1⟩,(hm _ hp).2,(hm _ hq).2⟩

end BinaryDictionary

#print axioms BinaryDictionary.decode_mask
#print axioms BinaryDictionary.certified
