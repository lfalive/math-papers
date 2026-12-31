import WdResidue
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! A uniform choice of one pair of classes per even target class. -/
namespace BinaryDictionary

theorem length_cost (h : ℕ) (hh : 1 ≤ h) :
    4*bits h ≤ 11*2^h := by
  induction h with
  | zero => omega
  | succ d ih =>
    by_cases hd : d < 2
    · rcases (show d=0 ∨ d=1 by omega) with e|e <;> subst d <;> decide
    have hi := ih (by omega)
    unfold bits length at *
    rw [pow_succ]
    omega

theorem cost (k : ℕ) (hk : 256 ≤ k) :
    1 ≤ Nat.log 2 k - 7 ∧
    512 * bits (Nat.log 2 k - 7) ≤ 11 * k := by
  have h : 8 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
  have h' := Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
  let d := Nat.log 2 k - 7
  have he : d + 7 = Nat.log 2 k := by unfold d; omega
  have hm : 2^d*128 ≤ k := by
    rw [show 128 = 2^7 by decide,←pow_add,he]
    exact h'
  have hl := length_cost d (by omega)
  exact ⟨by omega,by change 512 * bits d ≤ _; omega⟩

def Pair (P : ℕ → ℕ → Prop) (k n h : ℕ) : Prop :=
  ∃ p ∈ Finset.Ico (2^k/4) (2^k/2), P p (n-p) ∧ Dictionary h k p ∧ Dictionary h k (n-p)

theorem one_class {k h : ℕ} (hh : 0<h) (hk : bits h ≤ k) (r : ℕ) (hr : r%2=0) :
    ∃ c < modulus h, ∃ d < modulus h, c%2=1 ∧ d%2=1 ∧
      c+d ≡ r [MOD modulus h] ∧
      ∀ n, n ≡ r [MOD modulus h] → ∀ P : ℕ → ℕ → Prop,
        (∃ p ∈ Finset.Ico (2^k/4) (2^k/2), p ≤ n ∧ p ≡ c [MOD modulus h] ∧ P p (n-p)) →
        Pair P k n h := by
  obtain ⟨c,hc,d,hd,hc',hd',he,ha⟩ := encode hh hk r hr
  refine ⟨c,hc,d,hd,hc',hd',he,?_⟩
  intro n hn P h
  obtain ⟨p,hp,hpn,hpc,hP⟩ := h
  have hq : n-p ≡ d [MOD modulus h] :=
    hpc.add_left_cancel (by rw [Nat.add_sub_of_le hpn]; exact hn.trans he.symm)
  exact ⟨p,hp,hP,ha p _ hpc hq⟩

theorem given_supply {k n : ℕ} (hk : 256 ≤ k) (hn : 2^k ≤ n)
    (he : Even n) (P : ℕ → ℕ → Prop)
    (supply : ∀ b : ℕ, 512*b ≤ 11*k → ∀ c < 2^b, c%2=1 →
      ∃ p ∈ Finset.Ico (2^k/4) (2^k/2), p ≡ c [MOD 2^b] ∧ P p (n-p)) :
    Pair P k n (Nat.log 2 k - 7) := by
  obtain ⟨h1,h2⟩ := cost k hk
  obtain ⟨t,ht⟩ := he
  obtain ⟨c,hc,d,_,hc',_,_,h⟩ := one_class h1 (show bits (Nat.log 2 k-7) ≤ k by omega)
    n (by omega)
  obtain ⟨p,hp,hpc,hP⟩ := supply _ h2 c hc hc'
  have := (Finset.mem_Ico.mp hp).2
  exact h n (Nat.ModEq.refl _) P ⟨p,hp,by omega,hpc,hP⟩

end BinaryDictionary

#print axioms BinaryDictionary.length_cost
#print axioms BinaryDictionary.cost
#print axioms BinaryDictionary.one_class
#print axioms BinaryDictionary.given_supply
