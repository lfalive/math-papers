import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Finset
open scoped Classical
noncomputable section

/- Deterministic part of the joint two-row estimate, RowChecks/Joint.md.
   All bounds apply simultaneously to every allowed choice of external goals. -/
set_option maxHeartbeats 1800000
namespace SidonLists.Joint

variable {ι Ω : Type*}

/-- Threshold form of the sum of the largest k values. Any nonnegative
    threshold is safe, including ties at the k-th order statistic. -/
def cap (S : Finset ι) (k : ℕ) (a : ℝ) (f : ι → ℝ) : ℝ :=
  k*a + ∑ i ∈ S, max (f i - a) 0

lemma sum_le_cap {S J : Finset ι} (h : J ⊆ S) {k : ℕ} (hk : J.card ≤ k)
    {a : ℝ} (ha : 0 ≤ a) (f : ι → ℝ) : ∑ i ∈ J, f i ≤ cap S k a f := by
  calc
    _ ≤ ∑ i ∈ J, (a + max (f i-a) 0) := by
      apply sum_le_sum
      intro i _
      linarith only [le_max_left (f i-a) (0 : ℝ)]
    _ = (J.card : ℝ) * a + ∑ i ∈ J, max (f i-a) 0 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      unfold cap
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha
      · exact sum_le_sum_of_subset_of_nonneg h (by intros; exact le_max_right _ _)

variable [Fintype Ω] [DecidableEq ι]

def dot (f g : Ω → ℝ) : ℝ := ∑ x, f x*g x

def hits (b : Ω → ℝ) (z : ι → Ω → ℝ) (J : Finset ι) (x : Ω) :=
  b x + ∑ i ∈ J, z i x

omit [DecidableEq ι] in
theorem first_moment (b : Ω → ℝ) (z : ι → Ω → ℝ) {S J : Finset ι}
    (h : J ⊆ S) {k : ℕ} (hk : J.card ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    ∑ x, hits b z J x ≤ ∑ x, b x + cap S k a (fun i => ∑ x, z i x) := by
  unfold hits
  rw [sum_add_distrib, sum_comm (s := univ) (t := J)]
  exact add_le_add le_rfl (sum_le_cap h hk ha _)

lemma expand_sq (b : Ω → ℝ) (z : ι → Ω → ℝ) (J : Finset ι) :
    ∑ x, (hits b z J x)^2 =
    dot b b + ∑ i ∈ J, (dot (z i) (z i) + 2*dot b (z i) +
      ∑ j ∈ J.erase i, dot (z i) (z j)) := by
  have pt (x : Ω) : (hits b z J x)^2 = b x*b x +
      ∑ i ∈ J, (z i x*z i x + 2*(b x*z i x) +
        ∑ j ∈ J.erase i, z i x*z j x) := by
    have eq : (∑ i ∈ J, (z i x*z i x + 2*(b x*z i x) +
        ∑ j ∈ J.erase i, z i x*z j x)) =
        ∑ i ∈ J, (2*b x*z i x + z i x*(∑ j ∈ J, z j x)) := by
      apply sum_congr rfl
      intro i hi
      rw [mul_sum, ← add_sum_erase J (fun j => z i x*z j x) hi]
      ring
    rw [eq, sum_add_distrib, ← mul_sum, ← sum_mul]
    unfold hits
    ring
  simp_rw [pt]
  rw [sum_add_distrib, sum_comm (s := univ) (t := J)]
  refine congrArg (fun r => dot b b + r) (sum_congr rfl ?_)
  intro i _
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm (s := univ) (t := J.erase i)]
  rfl

def rowCost (b : Ω → ℝ) (z : ι → Ω → ℝ) (S : Finset ι)
    (k : ℕ) (a : ι → ℝ) (i : ι) :=
  dot (z i) (z i) + 2 * dot b (z i) +
    cap (S.erase i) (k-1) (a i) (fun j => dot (z i) (z j))

theorem second_moment (b : Ω → ℝ) (z : ι → Ω → ℝ) {S J : Finset ι}
    (h : J ⊆ S) {k : ℕ} (hk : J.card ≤ k)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {u : ℝ} (hu : 0 ≤ u) :
    ∑ x, (hits b z J x)^2 ≤ dot b b + cap S k u (rowCost b z S k a) := by
  rw [expand_sq]
  apply add_le_add le_rfl
  refine le_trans (sum_le_sum ?_) (sum_le_cap h hk hu _)
  intro i hi
  unfold rowCost
  apply add_le_add le_rfl
  apply sum_le_cap (erase_subset_erase i h) _ (ha i)
  rw [card_erase_of_mem hi]
  omega

end SidonLists.Joint
#print axioms SidonLists.Joint.first_moment
#print axioms SidonLists.Joint.second_moment
