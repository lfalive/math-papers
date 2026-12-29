import SparseDivisors
namespace SparseTransfer
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable {J : ℕ} (φ : ℕ →+ G)
def divisorCost (J : ℕ) := (J:ℝ)^2 + 2 * ∑ t ∈ Icc 1 (J^2), (t.divisors.card : ℝ)^2

lemma square_energy (hin : Faithful φ J) :
    energy (corr (ind (squares φ J))) ≤ divisorCost J := by
  let S := squares φ J
  let T := Icc 1 (J^2)
  let f := fun h => corr (ind S) h ^ 2
  have hz : ∀ h, 0 ≤ f h := fun h => sq_nonneg _
  have h₀ : f 0 ≤ (J:ℝ)^2 := by
    unfold f
    rw [count]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    have hs : S.card ≤ J := card_image_le.trans (by simp [Nat.card_Icc])
    exact (card_filter_le _ _).trans hs
  have hu : (∑ t ∈ T, f (φ t)) ≤ ∑ t ∈ T, (t.divisors.card : ℝ)^2 := by
    apply sum_le_sum
    intro t ht
    apply pow_le_pow_left₀ _ (by_divisors φ hin ht)
    rw [count]
    exact Nat.cast_nonneg _
  have ha := (sum_image_le_of_nonneg (s:=T) (g:=φ) (f:=f) (fun h _ => hz h)).trans hu
  have hb : ∑ h ∈ T.image (fun t => -φ t), f h ≤ ∑ t ∈ T, (t.divisors.card : ℝ)^2 := by
    refine (sum_image_le_of_nonneg (fun h _ => hz h)).trans ?_
    simpa only [f,reflect] using hu
  let U := ({0}:Finset G) ∪ T.image φ ∪ T.image (fun t => -φ t)
  have he : energy (corr (ind S)) = ∑ h ∈ U, f h := by
    symm
    apply sum_subset (subset_univ U)
    intro h _ hn
    have hh : h ∉ gaps S := fun hh => hn (square_gap φ hh)
    rw [show f h = corr (ind S) h ^ 2 from rfl,gap_support hh]
    simp
  change energy (corr (ind S)) ≤ _
  rw [he,divisorCost,two_mul,← add_assoc]
  refine (union_bound _ _ _ hz).trans (add_le_add ?_ hb)
  refine (union_bound _ _ _ hz).trans (add_le_add ?_ ha)
  simpa only [sum_singleton] using h₀

theorem square_bound (hin : Faithful φ J) (u g : G → ℝ) :
    (∑ j ∈ Icc 1 J, |response g u (φ (j^2))|)^4 ≤
      (energy g)^2 * energy u * (divisorCost J *
        ∑ h ∈ gaps (gaps (squares φ J)), |corr u h|) := by
  have h₁ : ∀ h ∈ gaps (gaps (squares φ J)), tower (ind (squares φ J)) (1+1) h ≤ divisorCost J :=
    fun h _ => (max_corr (corr (ind (squares φ J))) h).trans (square_energy φ hin)
  have h₂ := restrict (ind_pos _) g u 1 _ h₁ (fun _ h => support_twice h)
  rw [ind_sum,squares,sum_image] at h₂
  · simpa only [cost,pow_one,show 2-1=1 by decide,← pow_mul,show (2:ℕ)*2=4 by decide,squares] using h₂
  intro i hi j hj he
  have hu := Nat.pow_le_pow_left (mem_Icc.mp hi).2 2
  have hv := Nat.pow_le_pow_left (mem_Icc.mp hj).2 2
  have heq := hin (i^2) (j^2) (by omega) (by omega) he
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp heq

#print axioms square_energy
#print axioms square_bound
end SparseTransfer
