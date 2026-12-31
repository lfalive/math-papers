import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A subadditive loss for a bounded, nonnegative sequence. -/

open Finset
namespace ThreeWindows
noncomputable section

def Stops (n : ℕ) (f : ℕ → ℝ) := ∀ x, n ≤ x → f x = 0
def mass (n : ℕ) (f : ℕ → ℝ) := ∑ x ∈ range n, f x
def autocorr (n : ℕ) (f : ℕ → ℝ) (t : ℕ) := ∑ x ∈ range n, f x * f (x+t)
def loss (n : ℕ) (f : ℕ → ℝ) (C : ℝ) (t : ℕ) := C * mass n f - autocorr n f t

variable {n : ℕ} {f : ℕ → ℝ} {C : ℝ}

theorem Stops.extend (stop : Stops n f) {m : ℕ} (h : n ≤ m) : mass m f = mass n f := by
  symm
  apply sum_subset (range_mono h)
  exact fun i _ hi => stop i (le_of_not_gt (mt mem_range.mpr hi))

theorem shift_mass_le (stop : Stops n f) (pos : ∀ x, 0 ≤ f x) (s t : ℕ) :
    (∑ x ∈ range t, f (s+x)) ≤ mass n f := by
  have h : (∑ x ∈ range t, f (s+x)) ≤ mass (s+t) f := by
    unfold mass
    rw [sum_range_add]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => pos i)
  apply h.trans
  rcases le_total (s+t) n with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => pos i)
  exact (stop.extend h).le

theorem corr_total (stop : Stops n f) (pos : ∀ x, 0 ≤ f x) (k : ℕ) :
    2 * (∑ t ∈ range k, autocorr n f (t+1)) ≤ (mass n f)^2 := by
  induction n generalizing f with
  | zero => simp [autocorr, mass]
  | succ n ih =>
    let g := fun x => f (x+1)
    have hg : Stops n g := fun x hx => stop (x+1) (by omega)
    have hh : ∀ x, 0 ≤ g x := fun _ => pos _
    have hm : mass (n+1) f = mass n g + f 0 := sum_range_succ' f n
    have he (t : ℕ) : autocorr (n+1) f t = autocorr n g t + f 0 * f t := by
      unfold autocorr g
      rw [sum_range_succ', zero_add]
      simp only [Nat.add_right_comm _ 1 t]
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum, hm]
    have hw : (∑ t ∈ range k, f (t+1)) ≤ mass n g := by
      simpa only [zero_add,g] using shift_mass_le hg hh 0 k
    nlinarith only [ih hg hh, mul_le_mul_of_nonneg_left hw (pos 0), sq_nonneg (f 0)]

theorem loss_eq (n : ℕ) (f : ℕ → ℝ) (C : ℝ) (t : ℕ) :
    loss n f C t = ∑ x ∈ range n, f x * (C - f (x+t)) := by
  simp only [loss, mass, autocorr, mul_sub, sum_sub_distrib, ← sum_mul, mul_comm C]

theorem loss_nonneg (n : ℕ) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ C) (t : ℕ) :
    0 ≤ loss n f C t := by
  rw [loss_eq]
  exact sum_nonneg fun x _ => mul_nonneg (hb x).1 (sub_nonneg.mpr (hb _).2)

theorem triangle {a b c : ℝ} (ha : 0 ≤ a ∧ a ≤ C) (hb : 0 ≤ b ∧ b ≤ C)
    (hc : 0 ≤ c ∧ c ≤ C) :
    a * (C - c) ≤ a * (C - b) + b * (C - c) := by
  rcases le_total a b with h|h
  · exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hc.2)).trans
      (le_add_of_nonneg_left (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)))
  linarith only [mul_nonneg hb.1 (sub_nonneg.mpr ha.2),
    mul_nonneg hc.1 (sub_nonneg.mpr h)]

theorem loss_add (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ C) (s t : ℕ) :
    loss n f C (s+t) ≤ loss n f C s + loss n f C t := by
  let g := fun x => f x * (C - f (x+t))
  have hg : Stops n g := by
    intro x hx
    simp only [g, stop x hx, zero_mul]
  have hp : ∀ x, 0 ≤ g x := fun x => mul_nonneg (hb x).1 (sub_nonneg.mpr (hb _).2)
  simp only [loss_eq]
  apply le_trans _ (add_le_add (le_refl _) (shift_mass_le hg hp s n))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [g, Nat.add_comm s x, ← Nat.add_assoc]
  exact triangle (hb x) (hb (x+s)) (hb _)

end
end ThreeWindows

#print axioms ThreeWindows.Stops.extend
#print axioms ThreeWindows.shift_mass_le
#print axioms ThreeWindows.corr_total
#print axioms ThreeWindows.loss_eq
#print axioms ThreeWindows.loss_nonneg
#print axioms ThreeWindows.triangle
#print axioms ThreeWindows.loss_add
