import OpResponse

/-! The linear kernel and its exact finite-cardinality optimizer. -/
namespace OptimalShift
open Finset
noncomputable section

def affine (a b : ℝ) (i : ℕ) := a-b*i

variable {n : ℕ} {w : ℕ → ℝ}

theorem affine_drop (a b : ℝ) (i : ℕ) : drop (affine a b) i = b := by
  unfold drop affine
  rw [Nat.cast_succ]
  ring

theorem affine_form (a b : ℝ) (n : ℕ) (z : ℕ → ℝ) :
    form n z (mixed (kernel (affine a b))) = 2*b*(∑ i ∈ range n, z i^2) := by
  unfold form
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [mixed_diag,affine_drop]
    ring
  intro j _ h
  rcases lt_or_gt_of_ne h with e|e
  · rw [mixed_symm, mixed_strict _ e,affine_drop,affine_drop,sub_self,mul_zero]
  rw [mixed_strict _ e,affine_drop,affine_drop,sub_self,mul_zero]

theorem linear_energy (hw : cdf w n = 1) (a b : ℝ) :
    quad n w (kernel (affine a b)) =
      a - b*n/2 + 2*b*(∑ i ∈ range n, bias w i ^ 2) := by
  rw [expansion hw (kernel_symm _), affine_form]
  have h : ∑ i ∈ range n, bias w i * drift n (kernel (affine a b)) i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [drift_drop _ (mem_range.mp hi), affine_drop,affine_drop,sub_self,mul_zero]
  rw [h,sub_zero]
  simp only [corner,kernel,affine,gap,Nat.sub_self,Nat.zero_sub,Nat.sub_zero,
    zero_add,add_zero,Nat.cast_zero]
  ring

theorem ramp {r : ℕ} (hn : 2*r ≤ n+1)
    (hw : cdf w n = 1) (hc : ∀ i ≤ n, w i ≤ 1/(2*r:ℝ)) :
    ∀ i < r, bias w i ≤ ((i+1:ℕ):ℝ)/(2*r)-1/2 ∧
      1/2-((i+1:ℕ):ℝ)/(2*r) ≤ bias w (n-1-i) := by
  intro i hi
  have u : i < n := by omega
  have hx : cdf w i ≤ (i+1:ℕ)/(2*r:ℝ) := by
    apply le_trans (sum_le_card_nsmul _ _ (1/(2*r:ℝ)) (fun x hx => hc x (by
      have := mem_range.mp hx;omega)))
    rw [card_range,nsmul_eq_mul,←mul_div_assoc,mul_one]
  have he : cdf w n = cdf w (n-1-i) + ∑ j ∈ range (i+1), w (n-1-i+1+j) := by
    unfold cdf
    conv_lhs => rw [show n+1=n-1-i+1+(i+1) by omega,sum_range_add]
  have hy : ∑ j ∈ range (i+1), w (n-1-i+1+j) ≤ (i+1:ℕ)/(2*r:ℝ) := by
    apply le_trans (sum_le_card_nsmul _ _ (1/(2*r:ℝ)) (fun j hj => hc _ (by
      have := mem_range.mp hj;omega)))
    rw [card_range,nsmul_eq_mul,←mul_div_assoc,mul_one]
  unfold bias
  constructor <;> linarith only [hx,hy,he,hw]

end
end OptimalShift

#print axioms OptimalShift.affine_drop
#print axioms OptimalShift.affine_form
#print axioms OptimalShift.linear_energy
#print axioms OptimalShift.ramp
