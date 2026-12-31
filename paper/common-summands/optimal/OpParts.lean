import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A discrete second variation on a finite interval, with endpoint atoms. -/

open Finset
namespace OptimalShift
noncomputable section

def cdf (w : ℕ → ℝ) (i : ℕ) := ∑ a ∈ range (i+1), w a
def bias (w : ℕ → ℝ) (i : ℕ) := cdf w i - 1/2
def quad (n : ℕ) (w : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :=
  ∑ a ∈ range (n+1), w a * ∑ b ∈ range (n+1), w b * K a b
def corner (n : ℕ) (K : ℕ → ℕ → ℝ) := (K 0 0 + K 0 n + K n 0 + K n n)/4
def drift (n : ℕ) (K : ℕ → ℕ → ℝ) (i : ℕ) :=
  K (i+1) 0 + K (i+1) n - (K i 0 + K i n)
def mixed (K : ℕ → ℕ → ℝ) (i j : ℕ) :=
  K i j - K (i+1) j - (K i (j+1) - K (i+1) (j+1))
def form (n : ℕ) (z : ℕ → ℝ) (A : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range n, z i * ∑ j ∈ range n, z j * A i j

variable {w : ℕ → ℝ} {n : ℕ} {K : ℕ → ℕ → ℝ}

theorem abel_sum (w f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), w i * f i) =
    (f 0 + f n)/2 + (cdf w n - 1)*f n +
    ∑ i ∈ range n, bias w i * (f i - f (i+1)) := by
  induction n with
  | zero => simp [cdf]; ring
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    have e : cdf w (n+1) = cdf w n + w (n+1) := sum_range_succ _ _
    rw [e,bias]
    ring

theorem mean (hw : cdf w n = 1) (f : ℕ → ℝ) :
    (∑ i ∈ range (n+1), w i * f i) =
      (f 0 + f n)/2 + ∑ i ∈ range n, bias w i * (f i - f (i+1)) := by
  rw [abel_sum w f n,hw,sub_self,zero_mul,add_zero]

theorem expansion (hw : cdf w n = 1) (hs : ∀ a b, K a b = K b a) :
    quad n w K = corner n K - (∑ i ∈ range n, bias w i * drift n K i) +
      form n (bias w) (mixed K) := by
  let V a := ∑ b ∈ range (n+1), w b * K a b
  have hV : (V 0 + V n)/2 = corner n K -
      (∑ i ∈ range n, bias w i * drift n K i)/2 := by
    unfold V
    rw [mean hw (K 0),mean hw (K n)]
    have h : (∑ i ∈ range n, bias w i * (K 0 i - K 0 (i+1))) +
        (∑ i ∈ range n, bias w i * (K n i - K n (i+1))) =
        -(∑ i ∈ range n, bias w i * drift n K i) := by
      rw [←sum_add_distrib,←sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold drift
      rw [hs 0 i,hs n i,hs 0 (i+1),hs n (i+1)]
      ring
    unfold corner
    linarith only [h]
  have step (i : ℕ) : bias w i * (V i - V (i+1)) =
      -(bias w i * drift n K i)/2 + bias w i *
        (∑ j ∈ range n, bias w j * mixed K i j) := by
    have e : V i - V (i+1) =
        ∑ b ∈ range (n+1), w b * (K i b - K (i+1) b) := by
      simp only [V,mul_sub,sum_sub_distrib]
    rw [e,mean hw (fun b => K i b - K (i+1) b)]
    unfold mixed drift
    ring
  change (∑ i ∈ range (n+1), w i * V i) = _
  rw [mean hw V,hV,sum_congr rfl (fun i _ => step i),sum_add_distrib]
  unfold form
  simp only [div_eq_mul_inv,←sum_mul,sum_neg_distrib]
  ring

end
end OptimalShift

#print axioms OptimalShift.abel_sum
#print axioms OptimalShift.mean
#print axioms OptimalShift.expansion
