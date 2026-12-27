import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open Set MeasureTheory

noncomputable section
namespace OddCells

/-- A power divided by its factorial on the positive half-line. At degree zero
this is the indicator of a strict inequality, including at the origin. -/
def T (n : ℕ) (x : ℝ) : ℝ := if 0 < x then x^n/(n.factorial : ℝ) else 0

theorem T_mono (n : ℕ) : Monotone (T n) := by
  intro x y h
  unfold T
  split_ifs with hx hy
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le h n) (by positivity)
  · linarith
  · positivity
  · rfl

theorem T_cont (n : ℕ) : Continuous (T (n+1)) := by
  have he : T (n+1) = fun x : ℝ => (max x 0)^(n+1)/((n+1).factorial : ℝ) := by
    ext x
    rcases lt_or_ge 0 x with h | h
    · simp [T,h,max_eq_left h.le]
    · simp [T,not_lt_of_ge h,max_eq_right h]
  rw [he]
  fun_prop

theorem pow_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^(n+1)/((n+1).factorial:ℝ)) (x^n/(n.factorial:ℝ)) x := by
  have h := ((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial:ℝ)
  simp only [Pi.pow_apply, Nat.add_sub_cancel, mul_one] at h
  rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)] at h
  simpa only [Nat.factorial_succ, Nat.cast_mul] using h

theorem T_deriv_of_ne {x : ℝ} (n : ℕ) (hx : x ≠ 0) :
    HasDerivAt (T (n+1)) (T n x) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · have he : T n x = 0 := ite_eq_right hn.not_gt
    rw [he]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    exact ite_eq_right hy.not_gt
  · have he : T n x = x^n/(n.factorial:ℝ) := ite_eq_left hp
    rw [he]
    apply (pow_deriv n x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with y hy
    exact ite_eq_left hy

theorem T_deriv (n : ℕ) (x : ℝ) : HasDerivAt (T (n+2)) (T (n+1) x) x := by
  by_cases h : x = 0
  · subst x
    have hl : HasDerivWithinAt (T (n+2)) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro u hu
        exact ite_eq_right (not_lt_of_ge hu)
      · simp [T]
    have hr : HasDerivWithinAt (T (n+2)) 0 (Ici 0) 0 := by
      have hd := pow_deriv (n+1) 0
      simp only [zero_pow (Nat.succ_ne_zero n),zero_div] at hd
      apply hd.hasDerivWithinAt.congr
      · intro u hu
        rcases (show 0 ≤ u from hu).eq_or_lt with h | h
        · subst u
          simp [T]
        · exact ite_eq_left h
      · simp [T]
    have hh := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
    simpa [T] using hh
  · exact T_deriv_of_ne (n+1) h

/-- Convolution against a single bin. -/
def foldBin (p f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in (0:ℝ)..1, p x * f (y-x)

theorem T_integrable (n : ℕ) (y a b : ℝ) :
    IntervalIntegrable (fun x => -(T n (y-x))) volume a b := by
  have hm : Monotone (fun x => -(T n (y-x))) := by
    intro u v huv
    exact neg_le_neg (T_mono n (sub_le_sub_left huv y))
  exact hm.intervalIntegrable

theorem integrate_step {p q : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (q x) x)
    (hq : Continuous q) (n : ℕ) (y : ℝ) :
    foldBin p (T n) y = p 0 * T (n+1) y - p 1 * T (n+1) (y-1) +
      foldBin q (T (n+1)) y := by
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have ct : Continuous (fun x => T (n+1) (y-x)) :=
    (T_cont n).comp (continuous_const.sub continuous_id)
  have one (a b : ℝ) (hab : a ≤ b) (hy : y ≤ a ∨ b ≤ y) :
      (∫ x in a..b, p x * T n (y-x)) =
      p a * T (n+1) (y-a) - p b * T (n+1) (y-b) +
      ∫ x in a..b, q x * T (n+1) (y-x) := by
    have hd : ∀ x ∈ Ioo (min a b) (max a b),
        HasDerivAt (fun u => T (n+1) (y-u)) (-(T n (y-x))) x := by
      rw [min_eq_left hab,max_eq_right hab]
      intro x hx
      have hn : y-x ≠ 0 := by
        rcases hx with ⟨hx₁,hx₂⟩
        rcases hy with h | h <;> linarith
      simpa [Function.comp_def] using
        (T_deriv_of_ne n hn).comp x ((hasDerivAt_id' x).const_sub y)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := p) (v := fun u => T (n+1) (y-u))
      (u' := q) (v' := fun u => -(T n (y-u)))
      cp.continuousOn ct.continuousOn (fun x _ => hp x) hd
      (hq.intervalIntegrable a b) (T_integrable n y a b)
    simp only [mul_neg,intervalIntegral.integral_neg] at h
    linarith
  unfold foldBin
  by_cases h : 0 < y ∧ y < 1
  · have h1 := one 0 y h.1.le (.inr le_rfl)
    have h2 := one y 1 h.2.le (.inl le_rfl)
    have hf (a b : ℝ) : IntervalIntegrable (fun x => p x * T n (y-x)) volume a b := by
      have ha : Antitone (fun x => T n (y-x)) :=
        fun _ _ hle => T_mono n (sub_le_sub_left hle y)
      exact ha.intervalIntegrable.continuousOn_mul cp.continuousOn
    have hg (a b : ℝ) : IntervalIntegrable (fun x => q x * T (n+1) (y-x)) volume a b :=
      (hq.mul ct).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 y) (hf y 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hg 0 y) (hg y 1),h1,h2,sub_zero]
    ring
  · have hy : y ≤ 0 ∨ 1 ≤ y := by grind
    simpa using one 0 1 (by norm_num) hy

end OddCells
