import OpCenter

/-! An arbitrary perturbation of an affine distance kernel, including the cost of moving
the cumulative distribution away from the two saturated end intervals. -/
namespace OptimalShift
open Finset
noncomputable section

def endCharge (n : ℕ) (w v : ℕ → ℝ) := ∑ i ∈ range n, bias v i * dist w v i
def target (n : ℕ) (v f : ℕ → ℝ) (b : ℝ) (i : ℕ) := field n v (kernel f) i / (2*b)
def gain (n : ℕ) (v f : ℕ → ℝ) (b : ℝ) :=
  ∑ i ∈ range n, (field n v (kernel f) i)^2/(2*b)
def miss (n : ℕ) (w v f : ℕ → ℝ) (b : ℝ) :=
  ∑ i ∈ range n, (dist w v i - target n v f b i)^2

variable {n N k : ℕ} {w v f : ℕ → ℝ} {b s : ℝ}

theorem end_nonneg (hw : cdf w n = 1) (hc : ∀ i ≤ n, w i ≤ 1/s) :
    0 ≤ endCharge n w (atoms (aim n s)) := by
  apply sum_nonneg
  intro i hi
  obtain ⟨hx,hy⟩ := cdf_bounds hw hc (mem_range.mp hi)
  have h := project (t := 1/2) hx hy
  rw [bias,dist,atom_cdf]
  unfold aim
  linarith only [h]

theorem quad_add (n : ℕ) (w : ℕ → ℝ) (f g : ℕ → ℝ) :
    quad n w (kernel (f+g)) = quad n w (kernel f) + quad n w (kernel g) := by
  simp only [quad,kernel,Pi.add_apply,mul_add,sum_add_distrib]

theorem tilt (hw : cdf w n = 1) (hv : cdf v n = 1) (f : ℕ → ℝ) (a : ℝ) (hb : 0 < b) :
    quad n w (kernel (affine a b + f)) =
      quad n v (kernel (affine a b + f)) - gain n v f b + 4*b*endCharge n w v +
      2*b*miss n w v f b + quad n (w-v) (kernel f) := by
  have e (i : ℕ) : 2*b*(dist w v i - target n v f b i)^2 =
      2*b*dist w v i ^ 2 - 2*(dist w v i*field n v (kernel f) i) +
      (field n v (kernel f) i)^2/(2*b) := by
    unfold target
    field_simp
    ring
  have h := sum_congr (s₁ := range n) rfl fun i _ => e i
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at h
  rw [quad_add,quad_add,affine_cross hw hv,quad_diff (kernel_symm f) w v,
    field_eq hw hv,miss,h]
  unfold endCharge gain
  ring

theorem end_stability (hw : cdf w n = 1) (a : ℝ) (hb : 0 < b)
    (hk : k < N) (hn : n ≤ N) (hd : ∀ i < N, drop f (N-1-i) = drop f i)
    (down : ∀ i < k, drop f (i+1) ≤ drop f i)
    (up : ∀ i, k ≤ i → i < N-1 → drop f i ≤ drop f (i+1))
    (hf : 0 ≤ drop f k) (s : ℝ) :
    let u := atoms (aim n s)
    quad n u (kernel (affine a b + f)) - gain n u f b + 4*b*endCharge n w u +
      2*b*miss n w u f b ≤ quad n w (kernel (affine a b + f)) := by
  intro u
  have hu : cdf u n = 1 := aim_end n s
  have hz : cdf (w-u) n = 0 := by rw [cdf_diff,dist,hw,hu,sub_self]
  rw [tilt hw hu f a hb,zero_form hz]
  apply le_add_of_nonneg_right
  exact (mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)).trans
    (kernel_lower _ hk hn hd down up)

theorem signed_upper {e : ℝ} (w : ℕ → ℝ)
    (h : ∀ i ≤ n, ∀ j ≤ n, |kernel f i j| ≤ e) :
    |quad n w (kernel f)| ≤ e*(∑ i ∈ range (n+1), |w i|)^2 := by
  rw [sq,←mul_assoc,mul_sum]
  unfold quad
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,mul_comm _ |w i|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (h i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (abs_nonneg _)

end
end OptimalShift

#print axioms OptimalShift.end_nonneg
#print axioms OptimalShift.quad_add
#print axioms OptimalShift.tilt
#print axioms OptimalShift.end_stability
#print axioms OptimalShift.signed_upper
