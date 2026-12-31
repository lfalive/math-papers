import TailSample

/- Squared excess at a truncation controls a weighted sum even if
   the peak of the convolution is too high for a useful pointwise bound. -/
noncomputable section

namespace PairTails

open Finset Real

variable {ι κ : Type*}

lemma charge (S : Finset ι) (T : Finset κ) {y : ι → κ} (hy : Set.InjOn y S)
    (B : κ → ℝ) (hT : ∀ x ∉ T, B x = 0) {b L : ℝ} (hb : 0 ≤ b)
    (h : (∑ x ∈ T, leak b (B x)^2) ≤ L) (A : ι → ℝ) (hA : ∀ i ∈ S, 0 ≤ A i)
    {M : ℝ} (hm : (∑ i ∈ S, A i) ≤ M) :
    (∑ i ∈ S, A i * B (y i)) ≤ b*M + √(L * ∑ i ∈ S, A i ^ 2) := by
  have hh := (sample S T hy (fun x ↦ leak b (B x)^2) (fun _ ↦ sq_nonneg _)
    (fun x hx ↦ by simp [leak,hT x hx,hb])).trans h
  have hc := (sum_mul_sq_le_sq_mul_sq S (fun i ↦ leak b (B (y i))) A).trans
    (mul_le_mul_of_nonneg_right hh (sum_nonneg (fun _ _ ↦ sq_nonneg _)))
  calc
    _ ≤ ∑ i ∈ S, (b * A i + leak b (B (y i)) * A i) := by
      refine sum_le_sum fun i hi ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left (decompose b (B (y i))) (hA i hi)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hm hb) (le_sqrt_of_sq_le hc)

/-- Used on distinct shifts in the four-shift expansion. The weight at
    one location is a product of two atom masses. -/
theorem peak (S : Finset ι) (T : Finset κ) {y : ι → κ} (hy : Set.InjOn y S)
    (B : κ → ℝ) (hT : ∀ x ∉ T, B x = 0) {b L : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ L)
    (h : (∑ x ∈ T, leak b (B x)^2) ≤ L) (A : ι → ℝ) (hA : ∀ i ∈ S, 0 ≤ A i)
    {G H : ℝ} (hm : (∑ i ∈ S, A i) ≤ G) (hH : 0 ≤ H) (hp : ∀ i ∈ S, A i ≤ H) :
    (∑ i ∈ S, A i * B (y i)) ≤ b*G + √(L * (H*G)) := by
  have ha : (∑ i ∈ S, A i ^ 2) ≤ H*G := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hH)
    rw [mul_sum]
    exact sum_le_sum (fun i hi ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hp i hi) (hA i hi))
  exact (charge S T hy B hT hb h A hA hm).trans
    (add_le_add le_rfl (sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha hl)))

/-- One changed sign in the four-row expansion. Here the cubic bound
    on the weight comes from a self-convolution of the missing row. -/
theorem cubic (S : Finset ι) (T : Finset κ) {y : ι → κ} (hy : Set.InjOn y S)
    (B : κ → ℝ) (hT : ∀ x ∉ T, B x = 0) {b L : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ L)
    (h : (∑ x ∈ T, leak b (B x)^2) ≤ L) (A : ι → ℝ) (hA : ∀ i ∈ S, 0 ≤ A i)
    {M W : ℝ} (hm : (∑ i ∈ S, A i) ≤ M) (hw : (∑ i ∈ S, A i^3) ≤ W) :
    (∑ i ∈ S, A i * B (y i)) ≤ b*M + √(L * √(M*W)) := by
  have hn : ∀ i ∈ S, 0 ≤ A i^3 := fun i hi ↦ pow_nonneg (hA i hi) _
  have hu : (∑ i ∈ S, A i ^ 2)^2 ≤ M*W := by
    apply le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul S hA hn (fun _ _ ↦ (by ring : _ = _).le))
    exact mul_le_mul hm hw (sum_nonneg hn) ((sum_nonneg hA).trans hm)
  exact (charge S T hy B hT hb h A hA hm).trans
    (add_le_add le_rfl (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hu) hl)))

lemma solve {U B V : ℝ} (hV : 0 ≤ V)
    (h : U ≤ B + √(V*U)) (hU : 0 ≤ U) :
    U ≤ B + (V + √(V*(4*B+V)))/2 := by
  rcases le_total U B with hu | hu
  · linarith only [hu,hV,sqrt_nonneg (V*(4*B+V))]
  have hh : (U-B)^2 ≤ V*U := by
    rw [← sq_sqrt (mul_nonneg hV hU)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith only [h]) _
  have hd : (2*(U-B)-V)^2 ≤ V*(4*B+V) := by linarith only [hh]
  linarith only [le_sqrt_of_sq_le hd]

/-- Condition on the doubled coordinate. Dividing the sum by the number
    of endpoints leaves a quadratic inequality with the same tail cap. -/
theorem self (S : Finset ι) (T : Finset κ) {y : ι → κ} (hy : Set.InjOn y S)
    (B : κ → ℝ) (hB : ∀ x, 0 ≤ B x) (hT : ∀ x ∉ T, B x = 0)
    {b m V R : ℝ} (hb : 0 ≤ b) (hm : m ≤ S.card) (hV : 0 ≤ V)
    (h : (∑ x ∈ T, leak b (B x)^2) ≤ m*V)
    (hM : (∑ i ∈ S, B (y i)) ≤ S.card*R) :
    (∑ i ∈ S, B (y i)^2) ≤ S.card*(b*R + (V + √(V*(4*(b*R)+V)))/2) := by
  have hu := charge S T hy B hT hb (h.trans (mul_le_mul_of_nonneg_right hm hV))
    (fun i ↦ B (y i)) (fun _ _ ↦ hB _) hM
  simp only [← sq] at hu
  have hx := solve
    (mul_nonneg (Nat.cast_nonneg _) hV) hu (sum_nonneg (fun i _ ↦ sq_nonneg _))
  have hd : (S.card:ℝ)*V*(4*(b*(S.card*R))+S.card*V) =
      (S.card:ℝ)^2 * (V*(4*(b*R)+V)) := by ring
  rw [hd,sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg _)] at hx
  linarith only [hx]

#print axioms charge
#print axioms peak
#print axioms cubic
#print axioms solve
#print axioms self

end PairTails
