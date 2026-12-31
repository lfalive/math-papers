import OpClamp

/-! Translating the second variation from endpoint atoms to any reference law. -/
namespace OptimalShift
open Finset
noncomputable section

def bil (n : ℕ) (w v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), w i * ∑ j ∈ range (n+1), v j * K i j
def dist (w v : ℕ → ℝ) (i : ℕ) := cdf w i - cdf v i
def field (n : ℕ) (v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range (n+1), v j * (K (i+1) j - K i j)

variable {n : ℕ} {w v : ℕ → ℝ} {K : ℕ → ℕ → ℝ}

theorem abel_zero (w : ℕ → ℝ) (hw : cdf w n = 0) (f : ℕ → ℝ) :
    (∑ i ∈ range (n+1), w i * f i) =
    ∑ i ∈ range n, cdf w i * (f i - f (i+1)) := by
  rw [abel_sum,hw]
  simp only [bias,sub_mul]
  rw [sum_sub_distrib,←mul_sum,sum_range_sub']
  ring

theorem zero_form (hw : cdf w n = 0) (K : ℕ → ℕ → ℝ) :
    quad n w K = form n (cdf w) (mixed K) := by
  unfold quad form
  rw [abel_zero _ hw]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_sub_distrib]
  simp_rw [←mul_sub]
  rw [abel_zero _ hw]
  rfl

theorem bil_symm (hs : ∀ i j, K i j = K j i) (w v : ℕ → ℝ) (n : ℕ) :
    bil n w v K = bil n v w K := by
  simp only [bil,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

theorem bil_sub (n : ℕ) (w v u : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    bil n (w-v) u K = bil n w u K - bil n v u K := by
  simp only [bil,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem quad_diff (hs : ∀ i j, K i j = K j i) (w v : ℕ → ℝ) (n : ℕ) :
    quad n w K = quad n v K + 2*bil n (w-v) v K + quad n (w-v) K := by
  change bil n w w K = bil n v v K + 2*bil n (w-v) v K + bil n (w-v) (w-v) K
  rw [bil_sub,bil_sub,bil_symm hs w (w-v),bil_symm hs v (w-v),bil_sub,bil_sub,
    bil_symm hs v w]
  ring

theorem cdf_diff (w v : ℕ → ℝ) : cdf (w-v) = dist w v := by
  funext i
  simp only [cdf,dist,Pi.sub_apply,sum_sub_distrib]

theorem field_eq (hw : cdf w n = 1) (hv : cdf v n = 1) (K : ℕ → ℕ → ℝ) :
    bil n (w-v) v K = -(∑ i ∈ range n, dist w v i * field n v K i) := by
  have hz : cdf (w-v) n = 0 := by rw [cdf_diff,dist,hw,hv,sub_self]
  unfold bil field
  rw [abel_zero _ hz,cdf_diff,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sub,sum_sub_distrib]
  ring

theorem centered (hw : cdf w n = 1) (hv : cdf v n = 1) (hs : ∀ i j, K i j = K j i) :
    quad n w K = quad n v K - 2*(∑ i ∈ range n, dist w v i * field n v K i) +
      form n (dist w v) (mixed K) := by
  have hz : cdf (w-v) n = 0 := by rw [cdf_diff,dist,hw,hv,sub_self]
  rw [quad_diff hs w v n,field_eq hw hv,zero_form hz,cdf_diff]
  ring

theorem affine_cross (hw : cdf w n = 1) (hv : cdf v n = 1) (a b : ℝ) :
    quad n w (kernel (affine a b)) = quad n v (kernel (affine a b)) +
      4*b*(∑ i ∈ range n, bias v i * dist w v i) +
      2*b*(∑ i ∈ range n, dist w v i ^ 2) := by
  rw [linear_energy hw,linear_energy hv]
  have h (i) : (bias w i)^2 = (bias v i)^2 + 2*(bias v i * dist w v i) + dist w v i^2 := by
    unfold bias dist
    ring
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib,sum_add_distrib,←mul_sum]
  ring

end
end OptimalShift

#print axioms OptimalShift.abel_zero
#print axioms OptimalShift.zero_form
#print axioms OptimalShift.bil_symm
#print axioms OptimalShift.bil_sub
#print axioms OptimalShift.quad_diff
#print axioms OptimalShift.cdf_diff
#print axioms OptimalShift.field_eq
#print axioms OptimalShift.centered
#print axioms OptimalShift.affine_cross
