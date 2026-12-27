import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Monotone.Basic

namespace Kimberling

def Used (a b c : ℕ → ℕ) (n x : ℕ) : Prop :=
  ∃ i ≤ n, x = a i ∨ x = b i ∨ x = c i

structure System where
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  a0 : a 0 = 1
  b0 : b 0 = 2
  c0 : c 0 = 3
  pickA : ∀ n, IsLeast {k | 2 * b n ≤ k ∧ ¬ Used a b c n k} (a (n+1))
  pickB : ∀ n, IsLeast {k | 1 ≤ k ∧ ¬ Used a b c n k ∧ k ≠ a (n+1)} (b (n+1))
  add : ∀ n, c (n+1) = a (n+1) + b (n+1)

variable (S : System)

theorem cEq (n : ℕ) : S.c n = S.a n + S.b n := by
  cases n with
  | zero => rw [S.a0,S.b0,S.c0]
  | succ n => exact S.add n

theorem belowB (n k : ℕ) (hk : 1 ≤ k) (h : k ≤ S.b n) :
    Used S.a S.b S.c n k := by
  by_cases eq : k = S.b n
  · exact ⟨n,le_rfl,Or.inr (Or.inl eq)⟩
  cases n with
  | zero =>
    rw [S.b0] at h eq
    exact ⟨0,le_rfl,Or.inl (by rw [S.a0]; omega)⟩
  | succ n =>
    by_cases eq' : k = S.a (n+1)
    · exact ⟨n+1,le_rfl,Or.inl eq'⟩
    by_cases use : Used S.a S.b S.c n k
    · obtain ⟨i,hi,he⟩ := use
      exact ⟨i,by omega,he⟩
    have := (S.pickB n).2 (show k ∈ {t | 1 ≤ t ∧ ¬ Used S.a S.b S.c n t ∧
      t ≠ S.a (n+1)} from ⟨hk,use,eq'⟩)
    omega

theorem bStrict : StrictMono S.b := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_of_not_ge fun h =>
    (S.pickB n).1.2.1 (belowB S n _ (S.pickB n).1.1 h)

theorem bBound (n : ℕ) : n+2 ≤ S.b n := by
  induction n with
  | zero => simp [S.b0]
  | succ n ih => have := bStrict S (show n < n+1 by omega); omega

theorem aLower (n : ℕ) : 2 * S.b n ≤ S.a (n+1) := (S.pickA n).1.1

theorem aUpper (n : ℕ) : S.a (n+1) ≤ 2 * S.b n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have old (i : ℕ) (hi : i ≤ n) : S.a i < 2 * S.b i := by
      cases i with
      | zero => simp [S.a0,S.b0]
      | succ i =>
        have := ih i (by omega)
        have := bStrict S (show i < i+1 by omega)
        omega
    have gap (i j : ℕ) (hij : i < j) (hj : j ≤ n) : S.c i + 1 < S.c j := by
      rw [cEq S,cEq S]
      cases j with
      | zero => omega
      | succ j =>
        have := old i (by omega)
        have := aLower S j
        have := (bStrict S).monotone (show i ≤ j by omega)
        have := bStrict S hij
        omega
    by_contra ht
    have hits (x : ℕ) (hx : 2 * S.b n ≤ x) (hh : x < S.a (n+1)) :
        ∃ i ≤ n, S.c i = x := by
      have hu : Used S.a S.b S.c n x := by
        by_contra hn
        exact (not_le.mpr hh) ((S.pickA n).2 ⟨hx,hn⟩)
      obtain ⟨i,hi,hu⟩ := hu
      have := old i hi
      have := (bStrict S).monotone hi
      have := bBound S n
      exact ⟨i,hi,by omega⟩
    obtain ⟨i,hi,ei⟩ := hits (2*S.b n) le_rfl (by omega)
    obtain ⟨j,hj,ej⟩ := hits (2*S.b n + 1) (by omega) (by omega)
    rcases lt_trichotomy i j with h|h|h
    · have := gap i j h hj; omega
    · subst j; omega
    · have := gap j i h hi; omega

theorem aBelow (n : ℕ) : S.a n < 2 * S.b n := by
  cases n with
  | zero => simp [S.a0,S.b0]
  | succ n =>
    have := aUpper S n
    have := bStrict S (show n < n+1 by omega)
    omega

theorem aStrict : StrictMono S.a :=
  strictMono_nat_of_lt_succ fun n => (aBelow S n).trans_le (aLower S n)

theorem cStrict : StrictMono S.c := by
  intro i j hij
  rw [cEq S,cEq S]
  exact Nat.add_lt_add (aStrict S hij) (bStrict S hij)

theorem cLower (n : ℕ) : 3 * S.b n < S.c (n+1) := by
  rw [cEq S]
  have := aLower S n
  have := bStrict S (show n < n+1 by omega)
  omega

theorem cUpper (n : ℕ) : S.c n < 3 * S.b n := by
  rw [cEq S]
  have := aBelow S n
  omega

#print axioms Kimberling.aUpper
#print axioms Kimberling.cUpper

end Kimberling
