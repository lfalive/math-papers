import BShell

open Finset Real
noncomputable section
namespace Bank.Shell

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

def uniform (m : ι → ℕ) (_ : Grid m) := (Fintype.card (Grid m) : ℝ)⁻¹
def centre (m : ι → ℕ) (A : Finset ι) :=
  rowsum m A * (Fintype.card (Grid m) : ℝ)⁻¹
def value (A : Finset ι) (w : Grid m → ℝ) (K : ℝ) :=
  ∑ x, Real.exp (-K * spectrum A w x)

lemma size_pos (hm : ∀ i, 2 ≤ m i) : 0 < (Fintype.card (Grid m):ℝ) := by
  have h : Nonempty (Grid m) := ⟨fun i => ⟨0,by have := hm i; omega⟩⟩
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)

lemma uniform_sum (hm : ∀ i, 2 ≤ m i) : ∑ x, uniform m x = 1 := by
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (size_pos hm).ne']

lemma uniform_spectrum (m : ι → ℕ) (A : Finset ι) (x : Grid m) :
    spectrum A (uniform m) x = centre m A := by
  unfold spectrum uniform centre
  rw [← sum_mul]
  simp_rw [kernel_symm A x,column_sum]

lemma tangent (a b : ℝ) : Real.exp a * (b-a+1) ≤ Real.exp b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rwa [← Real.exp_add,add_sub_cancel] at h

lemma tangent_eq {a b : ℝ} (h : Real.exp a * (b-a+1) = Real.exp b) : a = b := by
  by_contra hn
  have ht := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr (Ne.symm hn)))
    (Real.exp_pos a)
  rw [← Real.exp_add,add_sub_cancel] at ht
  exact ht.ne h

def affine (A : Finset ι) (w : Grid m → ℝ) (K : ℝ) (x : Grid m) :=
  Real.exp (-K * centre m A) * ((-K * spectrum A w x) - (-K * centre m A) + 1)

lemma affine_sum (hm : ∀ i, 2 ≤ m i) (A : Finset ι) {w : Grid m → ℝ}
    (hw : ∑ x, w x = 1) (K : ℝ) :
    ∑ x, affine A w K x = value A (uniform m) K := by
  have h1 : ∑ x, spectrum A w x = ∑ _ : Grid m, centre m A := by
    rw [spectrum_sum A hw,← spectrum_sum A (uniform_sum hm)]
    simp_rw [uniform_spectrum]
  unfold affine value
  simp_rw [uniform_spectrum]
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,h1,mul_sum,sub_self,zero_add]
  simp [mul_comm]

/-- Uniform residue frequencies minimize the void transform on every shell. -/
theorem optimal (hm : ∀ i, 2 ≤ m i) (A : Finset ι) {w : Grid m → ℝ}
    (hw : ∑ x, w x = 1) (K : ℝ) :
    value A (uniform m) K ≤ value A w K := by
  rw [← affine_sum hm A hw]
  exact sum_le_sum fun _ _ => tangent _ _

/-- In the all-unit shell equality forces uniformity in every coordinate jointly. -/
theorem equality (hm : ∀ i, 2 ≤ m i) {w : Grid m → ℝ} (hw : ∑ x, w x = 1)
    {K : ℝ} (hK : K ≠ 0) :
    value univ (uniform m) K = value univ w K ↔ uniform m = w := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  rw [← affine_sum hm univ hw] at h
  have hs : ∀ x ∈ univ, affine univ w K x = Real.exp (-K * spectrum univ w x) :=
    (sum_eq_sum_iff_of_le (fun _ _ => tangent _ _)).mp h
  apply injective hm
  funext x
  rw [uniform_spectrum]
  exact mul_left_cancel₀ (neg_ne_zero.mpr hK) (tangent_eq (hs x (mem_univ _)))

end Bank.Shell
