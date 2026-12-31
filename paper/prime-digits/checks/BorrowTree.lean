import Mathlib
namespace BitProbe

/-- When the digits differ, the higher digit settles the borrow independently
of the two blocks of lower digits. -/
theorem decisive {a b m x y : ℕ} (ha : a < m) (hb : b < m)
    (hx : x ≤ 1) (hy : y ≤ 1) (hne : x ≠ y) :
    (x*m+a < y*m+b ↔ x < y) := by
  rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp <;> omega

inductive Tree where
  | leaf
  | branchBit (a b : Tree)

open BitProbe.Tree

/-- A downward scan. At each probe one bit value stops the scan. -/
inductive Scan (P : Tree → Prop) : Tree → Prop where
  | stop {t} (h : P t) : Scan P t
  | left {a b} (ha : P a) (hb : Scan P b) : Scan P (branchBit a b)
  | right {a b} (ha : Scan P a) (hb : P b) : Scan P (branchBit a b)

/-- At most one direct read, followed by a scan, per requested digit. -/
def Fits : ℕ → Tree → Prop
  | 0, t => t = leaf
  | n+1, t => Scan (Fits n) t ∨
      ∃ a b, t = branchBit a b ∧ Scan (Fits n) a ∧ Scan (Fits n) b

noncomputable def moment : Tree → ℝ
  | leaf => 1
  | branchBit a b => (3/4)*(moment a + moment b)

theorem scanBound {P : Tree → Prop} {t : Tree} {C : ℝ}
    (h : Scan P t) (hc : 0 ≤ C) (hb : ∀ x, P x → moment x ≤ C) :
    moment t ≤ 3*C := by
  induction h with
  | stop hx => linarith [hb _ hx]
  | left ha _ ih => rw [moment]; linarith [hb _ ha]
  | right _ ha ih => rw [moment]; linarith [hb _ ha]

theorem budget {n : ℕ} {t : Tree} (ht : Fits n t) : moment t ≤ 5^n := by
  induction n generalizing t with
  | zero =>
    change t = leaf at ht
    simp [ht,moment]
  | succ n ih =>
    have hh : ∀ x, Scan (Fits n) x → moment x ≤ 3*(5:ℝ)^n :=
      fun _ h => scanBound h (by positivity) (fun _ hx => ih hx)
    have hn : 0 < (5:ℝ)^n := by positivity
    rw [pow_succ]
    rw [Fits] at ht
    rcases ht with h | ⟨a,b,rfl,ha,hb⟩
    · linarith [hh t h]
    rw [moment]
    linarith [hh a ha, hh b hb]

end BitProbe
#print axioms BitProbe.decisive
#print axioms BitProbe.scanBound
#print axioms BitProbe.budget
