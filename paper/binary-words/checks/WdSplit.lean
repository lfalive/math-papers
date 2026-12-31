import WdPair

/-! One dictionary in the low bits of p, another just below the top bits
of q. The high interval depends only on the batch of targets. -/
open Finset
namespace BinaryDictionary

theorem small_log {h : ℕ} (hh : 11 ≤ h) : 125*(h+5) ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem split_cost {k : ℕ} (hk : 16384 ≤ k) :
    1 ≤ Nat.log 2 k - 3 ∧
    500 * (length (Nat.log 2 k - 3) + 6) ≤ 63*k := by
  have h : 14 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
  have h' := Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
  let t := Nat.log 2 k - 3
  have he : t + 3 = Nat.log 2 k := by unfold t; omega
  have hm : 2^t*8 ≤ k := by
    rw [show 8 = 2^3 by decide,←pow_add,he]
    exact h'
  have hl := small_log (h:=t) (by omega)
  exact ⟨by omega,by change 500 * (length t + 6) ≤ _; unfold length; omega⟩

def micro (k h : ℕ) := 2^(k-6-length h)
def macroSize (k : ℕ) := 2^(k-6)
def stride (h : ℕ) := 2^(1+length h)

theorem scales {k h : ℕ} (hk : length h + 6 ≤ k) :
    64*macroSize k = 2^k ∧ micro k h * 2^(length h) = macroSize k ∧
    0 < micro k h ∧ micro k h ≤ macroSize k := by
  refine ⟨?_,?_,Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide) (by omega)⟩
  · unfold macroSize
    rw [show 64 = 2^6 by decide,←pow_add,show 6+(k-6)=k by omega]
  · unfold micro macroSize
    rw [←pow_add,show k-6-length h+length h=k-6 by omega]

theorem high_code {k h : ℕ} (hh : 0<h) (hk : length h+6 ≤ k)
    (base : ℕ) (hb : macroSize k ∣ base) :
    ∃ b, base ≤ b ∧ b+micro k h ≤ base+macroSize k ∧
    ∀ q ∈ Ico b (b+micro k h), Dictionary h k q := by
  obtain ⟨w,hw,hW⟩ := universal h hh
  obtain ⟨_,he,hpos,_⟩ := scales hk
  refine ⟨base+micro k h*w,Nat.le_add_right _ _,?_,?_⟩
  · rw [add_assoc, ← Nat.mul_succ, ← he]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Ico.mp hq
  let e := q-(base+micro k h*w)
  have hd : h ≤ length h := by unfold length; have := Nat.two_pow_pos h; omega
  have hl : k-6-length h + length h = k-6 := by omega
  refine block hd (s:=k-6-length h) (by omega) hW
    (show e < micro k h by unfold e; omega) ?_
  rw [hl]
  change q ≡ e + micro k h*w [MOD macroSize k]
  symm
  apply (Nat.modEq_iff_dvd' (by unfold e; omega)).mpr
  rwa [show q-(e+micro k h*w)=base by unfold e; omega]

theorem low_code {k h : ℕ} (hh : 0<h) (hk : length h + 6 ≤ k) :
    ∃ c < stride h, c%2=1 ∧ ∀ p, p ≡ c [MOD stride h] → Dictionary h k p := by
  obtain ⟨w,hw,hW⟩ := universal h hh
  have hd : h ≤ length h := by unfold length; have := Nat.two_pow_pos h; omega
  refine ⟨1+2^1*w,?_,by omega,fun p hp =>
    block hd (s:=1) (by omega) hW (by decide : 1<2^1) hp⟩
  unfold stride
  rw [pow_add]
  omega

end BinaryDictionary

#print axioms BinaryDictionary.small_log
#print axioms BinaryDictionary.split_cost
#print axioms BinaryDictionary.scales
#print axioms BinaryDictionary.high_code
#print axioms BinaryDictionary.low_code
