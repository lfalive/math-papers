import BoxesBinary

namespace ShortProfile
open Finset
open scoped Classical
noncomputable section
variable {ι κ τ : Type} [DecidableEq τ] (S : Finset ι) (X : Finset κ) (u : ι → κ → ℝ)
    (v : κ → ℝ) (x y : κ → ℕ) (c : κ → τ) (a : ι → τ)
    (J K : ℕ) (t : ι → ℕ) {E : ℝ} (hE : 0 ≤ E)
    (g : ∀ i ∈ S, ∑ j ∈ S, |inner X (u i) (u j)| ≤ E) (ht : ∀ i ∈ S, t i < 2^K)

def rectSum (i : ι) (b : ℕ) :=
  ∑ z ∈ X, if x z < b ∧ y z < t i ∧ c z = a i then u i z * v z else 0

include hE g ht in
theorem rect (b : ι → ℕ) (hb : ∀ i ∈ S, b i < 2^J) :
    ∑ i ∈ S, (rectSum X u v x y c a t i (b i))^2 ≤
      (↑(J*K):ℝ)*((↑(J*K):ℝ)*(∑ z ∈ X, v z^2)*E) := by
  let l (d : ℕ × ℕ) (z : κ) := ((point d.1 (x z),point d.2 (y z)), c z)
  let r (d : ℕ × ℕ) (i : ι) := ((bound d.1 (b i),bound d.2 (t i)), a i)
  have he := keyed S X u v (grid J K) l r hE g
  rw [show (grid J K).card = J*K by simp [grid]] at he
  apply le_trans _ he
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : c z = a i
  · have hv : score (grid J K) l r i z = (if x z < b i ∧ y z < t i then (1:ℝ) else 0) := by
      simpa only [score,l,r,Prod.mk.injEq,h,and_true] using
        rectangle (x z) (b i) (y z) (t i) J K (hb i hi) (ht i hi)
    rw [hv]
    simp [h,mul_ite]
  simp [score,l,r,h]

include hE g ht in
theorem intervals (b d : ι → ℕ) (h : ∀ i ∈ S, b i ≤ d i) (hd : ∀ i ∈ S, d i < 2^J) :
    (∑ i ∈ S, (∑ z ∈ X, if b i ≤ x z ∧ x z < d i ∧ y z < t i ∧ c z = a i
      then u i z*v z else 0)^2) ≤ 4*((↑(J*K):ℝ)*((↑(J*K):ℝ)*(∑ z ∈ X, v z^2)*E)) := by
  have hb := rect S X u v x y c a J K t hE g ht b (fun i hi => (h i hi).trans_lt (hd i hi))
  have hw := rect S X u v x y c a J K t hE g ht d hd
  refine le_trans (b := ∑ i ∈ S, (2*(rectSum X u v x y c a t i (b i))^2 +
    2*(rectSum X u v x y c a t i (d i))^2)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    have hh : (∑ z ∈ X, if b i ≤ x z ∧ x z < d i ∧ y z < t i ∧ c z = a i
        then u i z*v z else 0) =
        rectSum X u v x y c a t i (d i) - rectSum X u v x y c a t i (b i) := by
      rw [rectSum,rectSum,← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      rcases lt_or_ge (x z) (b i) with hl|hl
      · simp [hl,hl.not_ge,hl.trans_le (h i hi)]
      simp [hl,hl.not_gt]
    rw [hh]
    nlinarith only [sq_nonneg (rectSum X u v x y c a t i (b i) + rectSum X u v x y c a t i (d i))]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hb,hw]

#print axioms rect
#print axioms intervals
end
end ShortProfile
