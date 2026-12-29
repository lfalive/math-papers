import ProfileGram

namespace ShortProfile
open Finset
open scoped Classical
noncomputable section
variable {ι κ β : Type}

def cut (v : κ → ℝ) (C : β → Finset κ) (b : β) (x : κ) :=
  if x ∈ C b then v x else 0
def load (B : Finset β) (C : β → Finset κ) (x : κ) := (B.filter fun b => x ∈ C b).card

theorem overlap_sq (B : Finset β) (X : Finset κ) (C : β → Finset κ) (v : κ → ℝ)
    {L : ℕ} (h : ∀ x ∈ X, load B C x ≤ L) :
    (∑ b ∈ B, ∑ x ∈ X, (cut v C b x)^2) ≤ L*∑ x ∈ X, (v x)^2 := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x hx
  simp only [cut,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h x hx)) (sq_nonneg _)

theorem choose_sum (B : Finset β) (T : Finset β) (w : β → ℝ) {K : ℕ}
    (hs : T ⊆ B) (hc : T.card ≤ K) :
    (∑ b ∈ T, w b)^2 ≤ K*∑ b ∈ B, (w b)^2 := by
  have he := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (mul_le_mul (Nat.cast_le.mpr hc)
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

/-- Each row may choose its own subcollection after seeing the entries.
There is no factor for the number of possible selections. -/
theorem maximal (S : Finset ι) (X : Finset κ) (u : ι → κ → ℝ)
    (v : κ → ℝ) (B : Finset β) (C : β → Finset κ) (choose : ι → Finset β)
    {E : ℝ} (hE : 0 ≤ E)
    (g : ∀ i ∈ S, ∑ j ∈ S, |inner X (u i) (u j)| ≤ E)
    {K L : ℕ} (hs : ∀ i ∈ S, choose i ⊆ B)
    (hc : ∀ i ∈ S, (choose i).card ≤ K) (hl : ∀ x ∈ X, load B C x ≤ L) :
    (∑ i ∈ S, (∑ b ∈ choose i, inner X (u i) (cut v C b))^2) ≤
      K*(L*(∑ x ∈ X, (v x)^2)*E) := by
  apply le_trans (sum_le_sum (fun i hi =>
    choose_sum B (choose i) (fun b => inner X (u i) (cut v C b)) (hs i hi) (hc i hi)))
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (sum_le_sum (fun b _ => bessel S X u (cut v C b) hE g))
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (overlap_sq B X C v hl) hE

#print axioms maximal
end
end ShortProfile
