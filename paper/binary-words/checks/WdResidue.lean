import WdWord
import Mathlib.Data.Nat.ModEq

open Finset
namespace BinaryDictionary

theorem block {k h d s z b w : ℕ} (hh : h ≤ d) (hk : s+d ≤ k)
    (hw : Dictionary h d w) (hb : b < 2^s)
    (hz : z ≡ b + 2^s*w [MOD 2^(s+d)]) : Dictionary h k z := by
  intro x hx
  obtain ⟨j,hj,he⟩ := hw x hx
  have hd : 2^(s+j)*2^h ∣ 2^(s+d) := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  have hm := hz.of_dvd hd
  have e : z/2^(s+j)%2^h = (b+2^s*w)/2^(s+j)%2^h := by
    rw [←Nat.mod_mul_right_div_self, ←Nat.mod_mul_right_div_self (b+_),hm]
  refine ⟨s+j,by omega,?_⟩
  rw [e,pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hb,zero_add,he]

theorem offset {m x : ℕ} (hx : x < m) (n : ℕ) :
    ∃ y < m, x+y ≡ n [MOD m] := by
  refine ⟨(n+m-x)%m,Nat.mod_lt _ (by omega),?_⟩
  have h : x ≡ x [MOD m] := Nat.ModEq.refl _
  refine (h.add (Nat.mod_modEq _ _)).trans ?_
  rw [Nat.add_sub_of_le (by omega : x ≤ n+m)]
  exact ((Nat.modEq_iff_dvd' (show n ≤ n+m by omega)).mpr
    (by rw [Nat.add_sub_cancel_left])).symm

def bits (h : ℕ) := 1 + length h + length h
def modulus (h : ℕ) := 2^(bits h)

theorem encode {k h : ℕ} (hh : 0<h) (hk : bits h ≤ k) (n : ℕ) (hn : n%2 = 0) :
    ∃ c < modulus h, ∃ d < modulus h, c%2=1 ∧ d%2=1 ∧
        c+d ≡ n [MOD modulus h] ∧
        ∀ p q : ℕ, p ≡ c [MOD modulus h] → q ≡ d [MOD modulus h] →
          Dictionary h k p ∧ Dictionary h k q := by
  obtain ⟨w,hw,hW⟩ := universal h hh
  let D := length h
  let M := 2^(1+D)
  have hf : modulus h = M*2^D := by unfold modulus bits; rw [pow_add]
  have hM : M = 2 * 2^D := by unfold M; rw [pow_add,pow_one]
  have h2 : 2 ∣ M := hM ▸ dvd_mul_right _ _
  have h1 : 1+2^1*w < M := by
    rw [hM]
    change w < 2^D at hw
    omega
  obtain ⟨b,hb,he⟩ := offset h1 n
  let d := b + M*w
  have hd : d < modulus h := by
    rw [hf]
    exact (Nat.add_lt_add_right hb (M*w)).trans_le
      (by rw [add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left M hw)
  obtain ⟨c,hc,hcd⟩ := offset hd n
  have hmod : M ∣ modulus h := hf ▸ dvd_mul_right _ _
  have hc' : c ≡ 1+2^1*w [MOD M] := by
    have e : d ≡ b [MOD M] := Nat.add_mul_mod_self_left b M w
    have g := (hcd.of_dvd hmod).trans he.symm
    rw [add_comm d] at g
    exact e.add_right_cancel g
  have hc2 : c%2=1 := by
    have h := hc'.of_dvd h2
    exact (show c%2=(1+2^1*w)%2 from h).trans (by omega)
  have hd2 : d%2=1 := by
    have h : (d+c)%2=n%2 := hcd.of_dvd (dvd_trans h2 hmod)
    rw [Nat.add_mod] at h
    omega
  have hD : h ≤ D := by
    unfold D length
    have := Nat.two_pow_pos h
    omega
  refine ⟨c,hc,d,hd,hc2,hd2,(by rw [add_comm]; exact hcd),?_⟩
  intro p q hp hq
  constructor
  · exact block hD (show 1+D ≤ k by unfold bits at hk; unfold D; omega)
      hW (by decide : 1 < 2^1) ((hp.of_dvd hmod).trans hc')
  · exact block hD (s:=1+D) hk hW hb hq

end BinaryDictionary

#print axioms BinaryDictionary.block
#print axioms BinaryDictionary.offset
#print axioms BinaryDictionary.encode
