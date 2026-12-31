import TailMoments

/- The two copies of the last row in a pair of four-row equations
   share two coordinates with the same sign and one with a changed sign.
   This file treats that case on the integers, before trimming. -/
noncomputable section

namespace PairTails

open Finset Real

structure Row where
  points : Finset ℤ
  atom : ℤ → ℝ
  nonneg : ∀ x, 0 ≤ atom x
  vanish : ∀ x ∉ points, atom x = 0
  mass : (∑ x ∈ points, atom x) ≤ 1

namespace Row

/-- Probability profile of dX+Y, before scaling to millionths. -/
def conv (A I : Row) (d s : ℤ) : ℝ :=
  ∑ x ∈ A.points, A.atom x * I.atom (s - d*x)

/-- The shared contribution of the two fixed coordinates has value t. -/
def joint (A I : Row) (u w t : ℤ) : ℝ :=
  ∑ x ∈ A.points, A.atom x * (I.atom (t+x+u) * I.atom (t-x+w))

lemma positive (A I : Row) (u w t : ℤ) : 0 ≤ joint A I u w t :=
  sum_nonneg fun _ _ ↦ mul_nonneg (A.nonneg _) (mul_nonneg (I.nonneg _) (I.nonneg _))

lemma slide (I : Row) (S : Finset ℤ) (φ : ℤ → ℤ) (hφ : Function.Injective φ)
    (delta : ℤ) :
    (∑ t ∈ S, I.atom (φ t + delta) * I.atom (φ t)) ≤
      ∑ z ∈ I.points, I.atom (z + delta) * I.atom z :=
  sample S I.points hφ.injOn (fun z ↦ I.atom (z + delta) * I.atom z)
    (fun _ ↦ mul_nonneg (I.nonneg _) (I.nonneg _)) (fun z hz ↦ by simp [I.vanish z hz])

/-- Summing over t erases one common coordinate. The remaining
    convolution uses coefficient -2 on the row with the changed sign. -/
theorem erase (A I : Row) (S : Finset ℤ) (u w : ℤ) :
    (∑ t ∈ S, joint A I u w t) ≤
      ∑ z ∈ I.points, I.atom z * conv A I (-2) (z+u-w) := by
  unfold joint conv
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := I.points)]
  refine sum_le_sum fun x _ ↦ ?_
  have h := I.slide S (fun t ↦ t-x+w) (fun a b hab ↦ by dsimp only at hab; omega) (2*x+u-w)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left h (A.nonneg x)) ?_)
  · rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun t _ ↦ by
      rw [show t-x+w+(2*x+u-w) = t+x+u by ring])
  · rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun z _ ↦ by
      rw [show z+u-w - -2*x = z+(2*x+u-w) by ring]
      ring)

/-- Conditioning over an arbitrary atom law with a pointwise cap. -/
theorem average (I : Row) (T : Finset ℤ) (B : ℤ → ℝ) (hT : ∀ x ∉ T, B x = 0)
    {b P L : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ P) (hP : ∀ z, I.atom z ≤ P)
    (hl : (∑ x ∈ T, leak b (B x)) ≤ L) (δ : ℤ) :
    (∑ z ∈ I.points, I.atom z * B (z+δ)) ≤ b + P*L := by
  have hs := (sample I.points T (y := fun z ↦ z+δ) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun x ↦ leak b (B x)) (fun _ ↦ leak_nonneg _ _)
    (fun x hx ↦ by simp [leak,hT x hx,hb])).trans hl
  calc
    _ ≤ ∑ z ∈ I.points, (b * I.atom z + P * leak b (B (z+δ))) := by
      refine sum_le_sum fun z _ ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left (decompose b (B (z+δ))) (I.nonneg z),
        mul_le_mul_of_nonneg_right (hP z) (leak_nonneg b (B (z+δ)))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add ((mul_le_mul_of_nonneg_left I.mass hb).trans_eq (mul_one _))
        (mul_le_mul_of_nonneg_left hs hp)

/-- A pointwise bound using a self-convolution of the last row. -/
theorem two (A I : Row) (u w t : ℤ) {K : ℝ} (hk : 0 ≤ K) (hK : ∀ x, A.atom x ≤ K) :
    joint A I u w t ≤ K * conv I I 1 (2*t+u+w) := by
  let B := fun z ↦ I.atom z * I.atom (2*t+u+w - 1*z)
  have h := sample A.points I.points (y := fun x ↦ t+x+u) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    B (fun _ ↦ mul_nonneg (I.nonneg _) (I.nonneg _))
    (fun x hx ↦ by simp [B,I.vanish x hx])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hk)
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  unfold B
  rw [show 2*t+u+w - 1*(t+x+u) = t-x+w by ring]
  exact mul_le_mul_of_nonneg_right (hK x) (mul_nonneg (I.nonneg _) (I.nonneg _))

/-- Cubic mass of the two-copy expression. -/
theorem cube (A I : Row) (S U : Finset ℤ) (u w : ℤ) {K D : ℝ}
    (hk : 0 ≤ K) (hK : ∀ x, A.atom x ≤ K) (hU : ∀ t ∉ U, conv I I 1 t = 0)
    (hD : (∑ t ∈ U, conv I I 1 t ^ 3) ≤ D) :
    (∑ t ∈ S, joint A I u w t ^ 3) ≤ K^3 * D := by
  have h := sample S U (y := fun t ↦ 2*t+u+w) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun t ↦ conv I I 1 t ^ 3)
    (fun t ↦ pow_nonneg (sum_nonneg (fun _ _ ↦ mul_nonneg (I.nonneg _) (I.nonneg _))) _)
    (fun t ht ↦ by simp [hU t ht])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans hD) (pow_nonneg hk 3))
  rw [mul_sum]
  exact sum_le_sum fun t _ ↦ (pow_le_pow_left₀ (positive A I u w t)
    (two A I u w t hk hK) 3).trans_eq (mul_pow ..)

#print axioms erase
#print axioms average
#print axioms two
#print axioms cube

end Row
end PairTails
