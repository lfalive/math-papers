import Mathlib

/-! Finite-frequency estimates for the four translates of a doubled row.
The characteristic function and table computations are separate inputs. -/
noncomputable section
namespace PrimePairSieve.Sparse.Packing.FourierPhase
open Finset Real

theorem triple {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*a*b*c ≤ a^3+b^3+c^3 := by
  have h := mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))
  linarith only [h]

theorem weighted {a b c u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 < u) :
    3*a*b*c ≤ a^3/u^2 + u*b^3 + u*c^3 := by
  have h := mul_le_mul_of_nonneg_right (triple ha (mul_nonneg hu.le hb)
    (mul_nonneg hu.le hc)) (show (0:ℝ) ≤ (u^2)⁻¹ by positivity)
  field_simp at h ⊢
  linarith only [h]

lemma shifted (s t : ℝ) :
    4*|cos s * cos t| ≤ 2+cos (2*s)+cos (2*t) := by
  rw [Real.cos_two_mul,Real.cos_two_mul,abs_mul]
  linarith only [sq_nonneg (|cos s| - |cos t|), sq_abs (cos s), sq_abs (cos t)]

variable {ι : Type*}

def test (S : Finset ι) (x f : ι → ℝ) : ℝ :=
  ∑ k ∈ S, (1+cos (2*x k))*f k

def phase (S : Finset ι) (a b c x y : ι → ℝ) : ℝ :=
  ∑ k ∈ S, a k*b k*c k*|cos (x k)*cos (y k)|

def single (u b : ι → ℝ) (k : ι) : ℝ := u k*(b k)^3

def twice (u a : ι → ℝ) (k : ι) : ℝ := (a k)^3/(u k)^2

/-- One location of the doubled coefficient. No symmetry of a weight
or multiplicity restriction on the angles is needed in this estimate. -/
theorem bound (S : Finset ι) (u a b c x y : ι → ℝ) {A B C : ℝ}
    (hu : ∀ k ∈ S, 0 < u k) (ha : ∀ k ∈ S, 0 ≤ a k)
    (hb : ∀ k ∈ S, 0 ≤ b k) (hc : ∀ k ∈ S, 0 ≤ c k)
    (ax : test S x (twice u a) ≤ A) (ay : test S y (twice u a) ≤ A)
    (bx : test S x (single u b) ≤ B) (byy : test S y (single u b) ≤ B)
    (cx : test S x (single u c) ≤ C) (cy : test S y (single u c) ≤ C) :
    6 * phase S a b c x y ≤ A+B+C := by
  let f := twice u a
  let g := single u b
  let h := single u c
  have key : 12 * phase S a b c x y ≤
      test S x f + test S y f + test S x g + test S y g + test S x h + test S y h := by
    unfold test phase
    rw [mul_sum]
    simp only [← sum_add_distrib]
    refine sum_le_sum ?_
    intro k hk
    have w : 3*a k*b k*c k ≤ f k+g k+h k :=
      weighted (ha k hk) (hb k hk) (hc k hk) (hu k hk)
    have p := shifted (x k) (y k)
    have m : 0 ≤ 3*a k*b k*c k :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ha k hk)) (hb k hk)) (hc k hk)
    have z := mul_le_mul w p (by positivity) (m.trans w)
    linarith only [z]
  change test S x f ≤ A at ax
  change test S y f ≤ A at ay
  change test S x g ≤ B at bx
  change test S y g ≤ B at byy
  change test S x h ≤ C at cx
  change test S y h ≤ C at cy
  linarith only [key,ax,ay,bx,byy,cx,cy]

theorem rotations {a b c p q r x y z A B C : ℝ}
    (ha : 6*a ≤ x+q+r) (hb : 6*b ≤ y+r+p) (hc : 6*c ≤ z+p+q)
    (ra : x+2*p ≤ 6*A) (rb : y+2*q ≤ 6*B) (rc : z+2*r ≤ 6*C) :
    (a+b+c)/3 ≤ (A+B+C)/3 := by
  linarith

#print axioms weighted
#print axioms shifted
#print axioms bound
#print axioms rotations
end PrimePairSieve.Sparse.Packing.FourierPhase
