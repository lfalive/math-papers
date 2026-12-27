import MExp

open Finset Real CoverBound
noncomputable section
namespace Pool

variable {P U : Finset ℕ} {k : ℕ} {a L K : ℝ}

lemma reciprocal_exp (ha : 0 ≤ a) (hl : 0 < L) :
    exp (-(a/L)) ≤ 1 - a/(L+a) := by
  rw [exp_neg,show 1-a/(L+a) = (a/L+1)⁻¹ by field_simp;ring]
  exact inv_anti₀ (by positivity) (add_one_le_exp _)

lemma start (E : ℕ → Finset ℕ) (hk : k < P.card)
    (ha : 0 ≤ a) (hl : 0 < L) (hs : (k:ℝ) ≤ K*L)
    (hc : (∑ n ∈ U, (deg E P n : ℝ)) * (L+a) ≤
      a * (P.card-(k:ℝ)) * U.card) :
    U.card * exp (-K*a) ≤ ∑ n ∈ U, survival E P k n ^ k := by
  have hp : 0 < (P.card:ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  have hb : (U.card:ℝ) * exp (-(a/L)) ≤ ∑ n ∈ U, survival E P k n := by
    apply le_trans (mul_le_mul_of_nonneg_left (reciprocal_exp ha hl) (Nat.cast_nonneg _))
    refine le_trans ?_ (sum_le_sum (s:=U) (fun n _ => show
      1-(deg E P n:ℝ)/((P.card-k:ℕ):ℝ) ≤ survival E P k n from le_max_left _ _))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,Nat.cast_sub hk.le]
    rw [mul_sub,mul_one,sub_le_sub_iff_left,← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    linarith only [hc]
  have he : exp (-K*a) ≤ exp (-(a/L))^k := by
    rw [← Real.exp_nat_mul,exp_le_exp]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs ha]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
    (power_lower (fun n => (surv E P k n).1) (exp_pos _).le hb k)

lemma comparison {D x N k C s d v : ℝ}
    (hl : 0 < L) (hx : 0 < x) (hn : 0 < N) (ha : 0 ≤ a) (hd : 0 < d)
    (hk : k ≤ K*L) (hkn : K*L ≤ N)
    (hu : s*(x/d-1) ≤ v) (hv : 0 ≤ v)
    (hc : D * L ≤ (N*C + 6*d)*x)
    (hh : (C+6*d/N)*(1+a/L) ≤ a*(1-K*L/N)*s*(1/d-1/x)) :
    D*(L+a) ≤ a*(N-k)*v := by
  have hh' : (N*C+6*d)*x*(L+a) ≤ a*(N-K*L)*(s*(x/d-1))*L := by
    have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ N*x*L by positivity)
    convert he using 1 <;> field_simp
  have hn' : a*(N-K*L)*(s*(x/d-1)) ≤ a*(N-k)*v := by
    exact (mul_le_mul_of_nonneg_left hu (mul_nonneg ha (sub_nonneg.mpr hkn))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hk]) ha) hv)
  apply le_of_mul_le_mul_right _ hl
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ L+a by positivity),hh',
    mul_le_mul_of_nonneg_right hn' hl.le]

end Pool
