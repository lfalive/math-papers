import MForce

open Finset Real CoverBound
noncomputable section
namespace Pool

variable {P U : Finset ℕ} {k : ℕ} {t D : ℝ}

lemma exp_descent (E : ℕ → Finset ℕ) (U : Finset ℕ) (hk : k < P.card)
    (ht : 0 ≤ t) (hsmall : t*D ≤ 1) (hD : ∀ p ∈ P, ((E p).card:ℝ) ≤ D)
    (i j : ℕ) (hi : i+j = k) :
    ∑ B ∈ P.powersetCard i, exp (-t * pot E U (survival E P k) j B) ≤
    P.card.choose i * exp (i*(t*D)^2 - t * ∑ n ∈ U, survival E P k n ^ k) := by
  induction i generalizing j with
  | zero =>
    have hj : j = k := by omega
    simp [hj,pot,rest]
  | succ i ih =>
    let b := survival E P k
    let c := ((P.card-i:ℕ):ℝ)
    let V := ∑ n ∈ U, b n ^ k
    have hs (B : Finset ℕ) (hB : B ∈ P.powersetCard i) :
        ∑ p ∈ P \ B, exp (-t * pot E U b j (insert p B)) ≤
          c * (exp ((t*D)^2) * exp (-t * pot E U b (j+1) B)) := by
      obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
      have he : (P \ B).card = P.card-i := by rw [card_sdiff_of_subset hb,hc]
      have hn : (P \ B).Nonempty := card_pos.mp (by omega)
      unfold c
      rw [← he]
      exact one_draw hn ht hsmall (fun p hp => pot_bounds E U B P k j p (hD p (mem_sdiff.mp hp).1))
        (pot_mean E U hk hb (by omega) j)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    rw [← step_sum P i (fun B => exp (-t * pot E U b j B))]
    refine (sum_le_sum hs).trans ?_
    rw [← mul_sum,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ih (j+1) (by omega)) (exp_pos _).le) (Nat.cast_nonneg _)).trans_eq ?_
    have hch : ((P.card.choose (i+1)):ℝ) * (i+1:ℝ) = (P.card.choose i:ℝ)*c := by
      unfold c
      exact_mod_cast Nat.choose_succ_right_eq P.card i
    rw [show ((i+1:ℕ):ℝ)*(t*D)^2 - t * V = (t*D)^2 + (i*(t*D)^2 - t*V) by
      push_cast;ring, exp_add]
    rw [← mul_assoc ((i:ℝ)+1),mul_comm ((i:ℝ)+1),hch]
    ring

theorem lower_tail (E : ℕ → Finset ℕ) (U : Finset ℕ) (hk : k < P.card)
    (ht : 0 ≤ t) (hsmall : t*D ≤ 1) (hD : ∀ p ∈ P, ((E p).card:ℝ) ≤ D)
    (L : ℝ) {F : Finset (Finset ℕ)} (hf : F ⊆ P.powersetCard k)
    (hF : ∀ B ∈ F, ((rest E U B).card:ℝ) ≤ L) :
    (F.card:ℝ) ≤ P.card.choose k * exp
      (k*(t*D)^2 - t * ((∑ n ∈ U, survival E P k n ^ k)-L)) := by
  have h := exp_descent E U hk ht hsmall hD k 0 rfl
  apply le_of_mul_le_mul_right _ (exp_pos (-t*L))
  rw [← nsmul_eq_mul,← sum_const]
  have he (B : Finset ℕ) (hB : B ∈ F) :
      exp (-t*L) ≤ exp (-t * pot E U (survival E P k) 0 B) := by
    apply exp_le_exp.mpr
    simp only [pot,pow_zero,sum_const,nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonpos_left (hF B hB) (neg_nonpos.mpr ht)
  refine (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg hf
    (fun _ _ _ => (exp_pos _).le)).trans (h.trans_eq ?_))
  rw [mul_assoc,← exp_add]
  congr 2
  ring

end Pool
