import ProfileGram
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat

namespace ShortProfile
open Finset
variable (S : Finset ℕ) (A : ℕ → ℝ) (i H : ℕ)

/-- A distance occurs at most once on either side of the fixed row. -/
theorem differences (ht : S ⊆ Icc 1 H) (hi : i ∈ S) (ha : ∀ j, 0 ≤ A j) :
    ∑ k ∈ S, A (Nat.dist i k) ≤ 2*∑ d ∈ range (H+1), A d := by
  rw [← sum_filter_add_sum_filter_not S (fun k => k ≤ i),two_mul]
  apply add_le_add
  · let U := S.filter (fun k => k ≤ i)
    have hin : Set.InjOn (Nat.dist i) U := by
      intro a hm b hn he
      have h₁ := (mem_filter.mp hm).2
      have h₂ := (mem_filter.mp hn).2
      simp only [Nat.dist] at he
      omega
    rw [← sum_image hin]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => ha j)
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have := (mem_Icc.mp (ht hi)).2
    have := (mem_filter.mp hk).2
    rw [mem_range,Nat.dist]
    omega
  let U := S.filter (fun k => ¬ k ≤ i)
  have hin : Set.InjOn (Nat.dist i) U := by
    intro a hm b hn he
    have h₁ := (mem_filter.mp hm).2
    have h₂ := (mem_filter.mp hn).2
    simp only [Nat.dist] at he
    omega
  rw [← sum_image hin]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => ha j)
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  have := (mem_filter.mp hk).2
  have := (mem_Icc.mp (ht (mem_filter.mp hk).1)).2
  rw [mem_range,Nat.dist]
  omega

variable {κ : Type} (X : Finset κ)
def residual (f g : ℕ → κ → ℝ) (i : ℕ) (j : κ) := f i j - g i j

theorem inner_sub (f g : ℕ → κ → ℝ) (k : ℕ) :
    inner X (residual f g i) (residual f g k) =
      inner X (f i) (f k) - inner X (f i) (g k) -
      inner X (g i) (f k) + inner X (g i) (g k) := by
  unfold inner residual
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by ring)

/-- All transfer hypotheses use the same difference index. -/
structure Inputs (H : ℕ) (f g : ℕ → κ → ℝ) (M : ℕ → ℝ) (A : ℕ → ℝ) (e : ℝ) : Prop where
  inside : S ⊆ Icc 1 H
  nonneg : ∀ d, 0 ≤ A d
  diag : ∀ i ∈ S, ∀ k ∈ S, |inner X (f i) (f k) - M (Nat.dist i k)| ≤ A (Nat.dist i k)
  mix : ∀ i ∈ S, ∀ k ∈ S, |inner X (f i) (g k) - M (Nat.dist i k)| ≤ e
  model : ∀ i ∈ S, ∀ k ∈ S, |inner X (g i) (g k) - M (Nat.dist i k)| ≤ e

theorem cost {H : ℕ} {f g : ℕ → κ → ℝ} {M : ℕ → ℝ} {e : ℝ}
    (h : Inputs S X H f g M A e) (hi : i ∈ S) :
    ∑ k ∈ S, |inner X (residual f g i) (residual f g k)| ≤
      2*(∑ d ∈ range (H+1), A d) + S.card*(3*e) := by
  have he : S.card*(3*e) = ∑ _ ∈ S, (3*e) := by simp
  rw [he]
  refine le_trans ?_ (add_le_add (differences S A i H h.inside hi h.nonneg) (le_refl _))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have ha := h.diag i hi k hk
  have hb := h.mix i hi k hk
  have hc := h.mix k hk i hi
  have hd := h.model i hi k hk
  rw [Nat.dist_comm,show inner X (f k) (g i) = inner X (g i) (f k) from
    sum_congr rfl (fun _ _ => mul_comm ..)] at hc
  rw [inner_sub]
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith

#print axioms differences
#print axioms cost
end ShortProfile
