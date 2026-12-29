import SparseCorrelation
namespace SparseTransfer
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G]

lemma dominate {a b : G → ℝ} (h : ∀ i, |a i| ≤ b i) (r : ℕ) :
    ∀ i, |tower a r i| ≤ tower b r i := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro i
    rw [tower,tower,corr,corr]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ih x) (ih (x+i)) (abs_nonneg _) ((abs_nonneg _).trans (ih x))

def response (g u : G → ℝ) (t : G) := ∑ x, g x * u (x+t)
lemma pair (g u a : G → ℝ) : dot g (applyShifts a u) = dot a (response g u) := by
  unfold dot applyShifts response
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def cost (r : ℕ) (g u : G → ℝ) :=
    energy g ^ (2^r) * energy u ^ (2^r-1)
omit [AddCommGroup G] in
lemma cost_pos (r : ℕ) (g u : G → ℝ) : 0 ≤ cost r g u :=
  mul_nonneg (pow_nonneg (energy_pos g) _) (pow_nonneg (energy_pos u) _)

theorem dual {b : G → ℝ} (hb : ∀ t, 0 ≤ b t) (g u : G → ℝ) (r : ℕ) :
    ((∑ t, b t * |response g u t|)^2)^(2^r) ≤
      cost r g u * ∑ h, tower b (r+1) h * |corr u h| := by
  let a := fun t => if 0 ≤ response g u t then b t else -b t
  have ha : ∀ t, |a t| ≤ b t := by
    intro t
    unfold a
    split <;> simp [abs_of_nonneg (hb t)]
  have he : (∑ t, b t * |response g u t|) = dot g (applyShifts a u) := by
    rw [pair,dot]
    apply sum_congr rfl
    intro t _
    unfold a
    split
    · next ht => rw [abs_of_nonneg ht]
    next ht => rw [abs_of_neg (lt_of_not_ge ht),neg_mul,mul_neg]
  rw [he]
  refine (lift a u g r).trans (mul_le_mul_of_nonneg_left ?_ (cost_pos r g u))
  apply sum_le_sum
  intro h _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (dominate ha _ h) (abs_nonneg _)

theorem restrict {b : G → ℝ} (hb : ∀ t, 0 ≤ b t) (g u : G → ℝ) (r : ℕ)
    (S : Finset G) {B : ℝ} (hB : ∀ h ∈ S, tower b (r+1) h ≤ B)
    (hz : ∀ h, h ∉ S → tower b (r+1) h = 0) :
    ((∑ t, b t * |response g u t|)^2)^(2^r) ≤
      cost r g u * (B * ∑ h ∈ S, |corr u h|) := by
  refine (dual hb g u r).trans (mul_le_mul_of_nonneg_left ?_ (cost_pos r g u))
  rw [← sum_subset (subset_univ S) (show ∀ h ∈ univ, h ∉ S →
    tower b (r+1) h * |corr u h| = 0 from fun h _ hh => by rw [hz h hh,zero_mul]),mul_sum]
  exact sum_le_sum fun h hh => mul_le_mul_of_nonneg_right (hB h hh) (abs_nonneg _)

#print axioms dual
#print axioms restrict
end SparseTransfer
