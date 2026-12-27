import Mathlib

open Finset Real
noncomputable section
namespace Bank.Shell

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}

abbrev Grid (m : ι → ℕ) := (i : ι) → Fin (m i)

def step {n : ℕ} (x y : Fin n) : ℝ := 1 - if x = y then 1 else 0
def invStep {n : ℕ} (x y : Fin n) : ℝ := 1 / ((n:ℝ)-1) - if x = y then 1 else 0

/-- Coordinates in A correspond to the primes at which the target residue is nonzero. -/
def kernel (A : Finset ι) (x y : Grid m) : ℝ :=
  ∏ i, if i ∈ A then step (x i) (y i) else 1

def spectrum (A : Finset ι) (w : Grid m → ℝ) (x : Grid m) :=
  ∑ y, kernel A x y * w y

def rowsum (m : ι → ℕ) (A : Finset ι) : ℝ :=
  ∏ i, if i ∈ A then (m i:ℝ) - 1 else m i

lemma step_sum {n : ℕ} (y : Fin n) : ∑ x, step x y = (n:ℝ) - 1 := by
  simp [step,sum_sub_distrib]

lemma step_symm {n : ℕ} (x y : Fin n) : step x y = step y x := by
  simp [step,eq_comm]

lemma kernel_symm (A : Finset ι) (x y : Grid m) : kernel A x y = kernel A y x := by
  unfold kernel
  apply prod_congr rfl
  intro i _
  rw [step_symm]

lemma column_sum (A : Finset ι) (y : Grid m) : ∑ x, kernel A x y = rowsum m A := by
  let f := fun (i : ι) (x : Fin (m i)) => if i ∈ A then step x (y i) else (1:ℝ)
  change (∑ x : Grid m, ∏ i, f i (x i)) = _
  rw [← Fintype.prod_sum f]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [f,hi,step_sum]

lemma spectrum_sum (A : Finset ι) {w : Grid m → ℝ} (h : ∑ y, w y = 1) :
    ∑ x, spectrum A w x = rowsum m A := by
  unfold spectrum
  rw [sum_comm]
  simp_rw [← sum_mul,column_sum,← mul_sum,h,mul_one]

lemma inverse_one {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) :
    ∑ z, invStep x z * step z y = if x = y then (1:ℝ) else 0 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  unfold invStep
  simp only [sub_mul,sum_sub_distrib,← mul_sum,step_sum,ite_mul,one_mul,zero_mul,
    Fintype.sum_ite_eq,one_div,inv_mul_cancel₀ (by linarith : (n:ℝ)-1 ≠ 0)]
  simp [step]

def inverse (x z : Grid m) := ∏ i, invStep (x i) (z i)

lemma cancel (hm : ∀ i, 2 ≤ m i) (x y : Grid m) :
    (∑ z, inverse x z * kernel univ z y) = if x = y then (1:ℝ) else 0 := by
  let f := fun (i : ι) (z : Fin (m i)) => invStep (x i) z * step z (y i)
  simp only [inverse,kernel,mem_univ,ite_true,← prod_mul_distrib]
  change (∑ z : Grid m, ∏ i, f i (z i)) = _
  rw [← Fintype.prod_sum f]
  have hf (i : ι) : (∑ z, f i z) = if x i = y i then (1:ℝ) else 0 :=
    inverse_one (hm i) _ _
  simp_rw [hf]
  rw [Fintype.prod_ite_zero,prod_const_one]
  by_cases h : x = y
  · simp [h]
  · simp [h,show ¬ ∀ i, x i = y i from fun a => h (funext a)]

lemma reconstruct (hm : ∀ i, 2 ≤ m i) (w : Grid m → ℝ) (x : Grid m) :
    ∑ z, inverse x z * spectrum univ w z = w x := by
  unfold spectrum
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,cancel hm]
  simp

theorem injective (hm : ∀ i, 2 ≤ m i) : Function.Injective (spectrum (m:=m) univ) := by
  intro w v h
  funext x
  rw [← reconstruct hm w x,← reconstruct hm v x,h]

end Bank.Shell
