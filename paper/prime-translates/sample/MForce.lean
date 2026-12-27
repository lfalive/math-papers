import MDraw
import BankFamilies

open Finset Real CoverBound
noncomputable section
namespace Pool

def survival (E : ℕ → Finset ℕ) (P : Finset ℕ) (k : ℕ) (n : ℕ) : ℝ :=
  max (1-(deg E P n:ℝ)/((P.card-k:ℕ):ℝ)) 0

def pot (E : ℕ → Finset ℕ) (U : Finset ℕ) (b : ℕ → ℝ) (j : ℕ) (B : Finset ℕ) :=
  ∑ n ∈ rest E U B, b n ^ j

variable {P B U : Finset ℕ} {k j : ℕ} {t D : ℝ}

lemma surv (E : ℕ → Finset ℕ) (P : Finset ℕ) (k n : ℕ) :
    0 ≤ survival E P k n ∧ survival E P k n ≤ 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (by positivity)) zero_le_one⟩

lemma single_surv (E : ℕ → Finset ℕ) (hk : k < P.card) (hB : B ⊆ P) (hi : B.card ≤ k)
    (n : ℕ) :
    (P \ B).card * survival E P k n ≤ (((P \ B).filter fun p => n ∉ E p).card:ℝ) := by
  have hN : 0 < ((P.card-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hs : ((P.card-k:ℕ):ℝ) ≤ (P \ B).card := by
    rw [card_sdiff_of_subset hB]
    exact_mod_cast Nat.sub_le_sub_left hi _
  have hc : (((P \ B).filter fun p => n ∈ E p).card:ℝ) ≤ deg E P n :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))
  have he := card_filter_add_card_filter_not (s:=P \ B) (fun p => n ∈ E p)
  have ht := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_add] at ht
  unfold survival
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]
  refine max_le ?_ (by positivity)
  have hq := mul_le_mul_of_nonneg_right hs (div_nonneg (Nat.cast_nonneg (α:=ℝ) (deg E P n)) hN.le)
  rw [mul_div_cancel₀ _ hN.ne'] at hq
  linarith only [ht,hc,hq]

lemma pot_mean (E : ℕ → Finset ℕ) (U : Finset ℕ) (hk : k < P.card) (hB : B ⊆ P)
    (hi : B.card ≤ k) (j : ℕ) :
    (P \ B).card * pot E U (survival E P k) (j+1) B ≤
      ∑ p ∈ P \ B, pot E U (survival E P k) j (insert p B) := by
  unfold pot
  simp_rw [rest_insert,sdiff_eq_filter (rest E U B),sum_filter]
  rw [sum_comm (s:=P \ B),mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [pow_succ,← sum_filter,sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (single_surv E hk hB hi n)
    (pow_nonneg (surv E P k n).1 j))
  ring

lemma pot_bounds (E : ℕ → Finset ℕ) (U B P : Finset ℕ) (k j p : ℕ)
    (hD : ((E p).card:ℝ) ≤ D) :
    pot E U (survival E P k) j B - D ≤ pot E U (survival E P k) j (insert p B) ∧
    pot E U (survival E P k) j (insert p B) ≤ pot E U (survival E P k) j B := by
  unfold pot
  rw [rest_insert]
  have he := sum_inter_add_sum_sdiff (rest E U B) (E p) (fun n => survival E P k n ^ j)
  have hc : ∑ n ∈ rest E U B ∩ E p, survival E P k n ^ j ≤ D := by
    apply le_trans (sum_le_sum (s:=rest E U B ∩ E p)
      (g:=fun _ => (1:ℝ)) (fun n _ => pow_le_one₀ (surv E P k n).1 (surv E P k n).2))
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hD
  constructor
  · linarith
  · exact sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun n _ _ => pow_nonneg (surv E P k n).1 _)

end Pool
