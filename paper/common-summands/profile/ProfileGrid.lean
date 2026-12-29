import ProfileEval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BuchstabGrid

def Contains (X : ℕ → ℝ) (i : ℕ) (b : Bound) := (b.lo:ℝ) ≤ X i ∧ X i ≤ (b.hi:ℝ)
structure Enclosure (X : ℕ → ℝ) : Prop where
  init : ∀ i ≤ width, Contains X (width+i) unit
  step : ∀ i, width ≤ i → i < 6*width → ∀ b x y,
    Contains X (width+i) b → Contains X i x → Contains X (i+1) y →
    Contains X (width+i+1) (advance b x y i)

variable {X : ℕ → ℝ} (h : Enclosure X)

def Row (X : ℕ → ℝ) (n : ℕ) (f : Cell → Bound) : Prop :=
  ∀ i ≤ width, Contains X (n*width+i) (f (run i))

include h in
theorem scan (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 5) (f g : Cell → Bound)
    (prev : Row X n f)
    (hs : f (run width) = g start)
    (he : ∀ i, g (run (i+1)) = advance (g (run i)) (f (run i)) (f (run (i+1))) (n*width+i)) :
    Row X (n+1) g := by
  intro i hi
  induction i with
  | zero =>
    rw [run,← hs,Nat.add_zero,Nat.succ_mul]
    exact prev width le_rfl
  | succ i ih =>
    have hd : width ≤ n*width+i :=
      le_trans (Nat.le_mul_of_pos_left _ hn) (Nat.le_add_right ..)
    have hb := Nat.mul_le_mul_right width hu
    have hl : n*width+i < 6*width := by omega
    rw [he,show (n+1)*width+(i+1) = width+(n*width+i)+1 by ring]
    apply h.step _ hd hl
    · rw [show width+(n*width+i) = (n+1)*width+i by ring]
      exact ih (by omega)
    · exact prev i (by omega)
    rw [Nat.add_assoc]
    exact prev (i+1) hi

theorem all (hh : Enclosure X) : Row X 6 Cell.e := by
  have h₁ : Row X 1 (fun _ => unit) := by
    intro i hi
    rw [one_mul]
    exact hh.init i hi
  have h₂ : Row X 2 Cell.a :=
    scan hh 1 (by decide) (by decide) _ _ h₁ rfl (by intro i; rw [run];simp [nextCell])
  have h₃ := scan hh 2 (by decide) (by decide) _ Cell.b h₂ joins.1 (by intro i;rw [run];rfl)
  have h₄ := scan hh 3 (by decide) (by decide) _ Cell.c h₃ joins.2.1 (by intro i;rw [run];rfl)
  have h₅ := scan hh 4 (by decide) (by decide) _ Cell.d h₄ joins.2.2.1 (by intro i;rw [run];rfl)
  exact scan hh 5 (by decide) (by decide) _ Cell.e h₅ joins.2.2.2 (by intro i;rw [run];rfl)

theorem endpoint (hh : Enclosure X) :
    3469702682589280 ≤ X 61800 ∧ X 61800 ≤ 3469937371262103 := by
  have h₆ := all hh 1800 (by decide)
  rw [value] at h₆
  norm_num [Contains,width] at h₆
  exact h₆

#print axioms endpoint
end BuchstabGrid
