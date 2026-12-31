import OpDominance

/-! A lower bound and a stability inequality for the perturbed kernel. -/
namespace OptimalShift
open Finset
noncomputable section

variable {n N k : ℕ} {w f : ℕ → ℝ} {c : ℝ}

def response (n : ℕ) (f : ℕ → ℝ) (c : ℝ) (i : ℕ) :=
  drift n (kernel f) i / (4*c)

def residual (n : ℕ) (w f : ℕ → ℝ) (c : ℝ) :=
  form n (bias w) (mixed (kernel f)) - 2*c*(∑ i ∈ range n, bias w i ^ 2)

theorem drift_drop (f : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    drift n (kernel f) i = drop f (n-1-i) - drop f i := by
  unfold drift kernel drop
  rw [show gap (i+1) 0=i+1 by unfold gap;omega, show gap i 0=i by unfold gap;omega,
    show gap (i+1) n=n-1-i by unfold gap;omega,show gap i n=n-1-i+1 by unfold gap;omega]
  ring

theorem exact_response (hw : cdf w n = 1) (f : ℕ → ℝ) (hc : 0 < c) :
    quad n w (kernel f) = corner n (kernel f) -
      (∑ i ∈ range n, (drift n (kernel f) i)^2/(8*c)) +
      2*c*(∑ i ∈ range n, (bias w i - response n f c i)^2) + residual n w f c := by
  have step (i : ℕ) : 2*c*(bias w i - response n f c i)^2 =
      2*c*(bias w i)^2 - bias w i*drift n (kernel f) i + (drift n (kernel f) i)^2/(8*c) := by
    unfold response
    field_simp
    ring
  have he := sum_congr (s₁ := range n) rfl (fun i _ => step i)
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum] at he
  rw [expansion hw (kernel_symm f),he,residual]
  ring

theorem no_deficit (w : ℕ → ℝ) (hk : k < N) (hn : n ≤ N)
    (hd : ∀ a < N, drop f (N-1-a) = drop f a)
    (down : ∀ i < k, drop f (i+1) ≤ drop f i)
    (up : ∀ i, k ≤ i → i < N-1 → drop f i ≤ drop f (i+1))
    (h : c ≤ drop f k) : 0 ≤ residual n w f c := by
  apply sub_nonneg.mpr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (sum_nonneg fun i _ => sq_nonneg _)).trans (kernel_lower _ hk hn hd down up)

theorem stability (hw : cdf w n = 1) (hk : k < N) (hn : n ≤ N)
    (hd : ∀ a < N, drop f (N-1-a) = drop f a)
    (down : ∀ i < k, drop f (i+1) ≤ drop f i)
    (up : ∀ i, k ≤ i → i < N-1 → drop f i ≤ drop f (i+1))
    (hc : 0 < c) (h : c ≤ drop f k) :
    corner n (kernel f) - (∑ i ∈ range n, (drift n (kernel f) i)^2/(8*c)) +
      2*c*(∑ i ∈ range n, (bias w i - response n f c i)^2) ≤ quad n w (kernel f) := by
  rw [exact_response hw f hc]
  exact le_add_of_nonneg_right (no_deficit w hk hn hd down up h)

end
end OptimalShift

#print axioms OptimalShift.drift_drop
#print axioms OptimalShift.exact_response
#print axioms OptimalShift.no_deficit
#print axioms OptimalShift.stability
