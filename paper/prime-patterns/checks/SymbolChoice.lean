import Mathlib

/- Double counting to retain positive density in all remaining lists at once.
   The input is a lower bound for compatible configurations over good tuples. -/
namespace SymbolChoice
open Finset
noncomputable section
open scoped Classical

variable {I C : Type*} [Fintype I] [Fintype C] {B : I → Type*} [∀ i, Fintype (B i)]

def size (A : Type*) [Fintype A] : ℝ := Fintype.card A

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_mono {a b : Prop} (h : a → b) : bit a ≤ bit b := by
  unfold bit
  split_ifs <;> norm_num
  tauto

private def swapAt (B : I → Type*) (i : I) :
    ((∀ j, B j) × B i) ≃ ((∀ j, B j) × B i) :=
  Equiv.ofBijective (fun z => (Function.update z.1 i z.2, z.1 i)) (by
    apply Function.Involutive.bijective
    rintro ⟨x,y⟩
    simp)

theorem marginal (i : I) (f : B i → ℝ) :
    (∑ x : ∀ j, B j, f (x i)) * size (B i) =
      (∑ y, f y) * size (∀ j, B j) := by
  have h := Equiv.sum_comp (swapAt B i) (fun z => f z.2)
  change (∑ z : (∀ j, B j) × B i, f (z.1 i)) =
    ∑ z : (∀ j, B j) × B i, f z.2 at h
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  unfold size
  rw [mul_comm, mul_comm _ (Fintype.card (∀ j, B j) : ℝ)]
  exact h

def works (g : C → ∀ i, B i → Prop) (c : C) (x : ∀ i, B i) : ℝ :=
  bit (∀ i, g c i (x i))

def rich (g : C → ∀ i, B i → Prop) (δ : ℝ) (c : C) : Prop :=
  ∀ i, δ * size (B i) ≤ ∑ y, bit (g c i y)

private theorem size_pos (A : Type*) [Fintype A] [Nonempty A] : 0 < size A := by
  unfold size
  exact_mod_cast Fintype.card_pos

variable [∀ i, Nonempty (B i)] {δ : ℝ}

omit [Fintype C] in
theorem retain (g : C → ∀ i, B i → Prop) (c : C)
    (h : δ * size (∀ i, B i) ≤ ∑ x, works g c x) : rich g δ c := by
  intro i
  have major : δ * size (∀ i, B i) ≤ ∑ x : ∀ j, B j, bit (g c i (x i)) := by
    exact h.trans (sum_le_sum fun x _ => bit_mono (fun hall => hall i))
  have a := mul_le_mul_of_nonneg_right major (size_pos (B i)).le
  rw [marginal i (fun y => bit (g c i y)), mul_right_comm] at a
  exact le_of_mul_le_mul_right a (size_pos _)

theorem popular (g : C → ∀ i, B i → Prop) (good : (∀ i, B i) → Prop)
    (hδ : 0 ≤ δ)
    (mass : size (∀ i, B i) ≤ 2 * ∑ x, bit (good x))
    (many : ∀ x, good x → 4*δ*size C ≤ ∑ c, works g c x) :
    δ * size C ≤ ∑ c, bit (rich g δ c) := by
  have low : ∀ x, 4*δ*size C * bit (good x) ≤ ∑ c, works g c x := by
    intro x
    by_cases h : good x
    · simpa [bit,h] using many x h
    · rw [show bit (good x) = 0 by simp [bit,h], mul_zero]
      apply sum_nonneg
      intro c _
      unfold works bit
      split <;> norm_num
  have high : ∀ c, (∑ x, works g c x) ≤ (δ + bit (rich g δ c)) * size (∀ i, B i) := by
    intro c
    by_cases h : rich g δ c
    · calc
        _ ≤ ∑ _ : ∀ i, B i, (1:ℝ) := by
          apply sum_le_sum
          intro x _
          unfold works bit
          split <;> norm_num
        _ = size (∀ i, B i) := by simp [size]
        _ ≤ _ := by
          rw [show bit (rich g δ c) = 1 by simp [bit,h]]
          exact le_mul_of_one_le_left (size_pos _).le (by linarith)
    · rw [show bit (rich g δ c) = 0 by simp [bit,h], add_zero]
      exact le_of_not_ge (fun hg => h (retain g c hg))
  have a := sum_le_sum (s := univ) (fun x _ => low x)
  rw [← mul_sum, sum_comm] at a
  have q := a.trans (sum_le_sum (s := univ) fun c _ => high c)
  rw [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at q
  have nonneg : 0 ≤ size C := by unfold size; positivity
  have b := mul_le_mul_of_nonneg_left mass (show 0 ≤ 2 * δ * size C by positivity)
  apply le_of_mul_le_mul_right _ (size_pos (∀ i, B i))
  unfold size at *
  linarith

#print axioms bit_mono
#print axioms marginal
#print axioms retain
#print axioms popular
end
end SymbolChoice
