import KCancel

namespace Kimberling
open Filter Topology

variable (S : System) {α : ℝ}

theorem count_little_o (hα : Balance α) :
    Tendsto (fun n : ℕ => F S n / (n : ℝ)^α) atTop (𝓝 0) := by
  have hf := (scaled_zero S hα).comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Function.comp_apply,scaled,profile]
  rw [Real.exp_log hn',Nat.floor_natCast,Real.rpow_def_of_pos hn',
    neg_mul,Real.exp_neg,mul_comm,div_eq_mul_inv,mul_comm α]

private theorem dominates_zero {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |f n| ≤ g n) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h,hg.eventually (gt_mem_nhds hε)] with n hn he
  rw [Real.dist_eq,sub_zero]
  exact hn.trans_lt he

private theorem const_div (hα : Balance α) (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)^α) atTop (𝓝 0) := by
  have h := (tendsto_rpow_atTop hα.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_const_nhds.div_atTop h

private theorem rescale {x y A B c d : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hB : B ≤ d*A) (hx : |x| ≤ c+|y|) :
    |x/A| ≤ c/A + d*|y/B| := by
  rw [abs_div,abs_div,abs_of_pos ha,abs_of_pos hb]
  have h1 := mul_le_mul_of_nonneg_right hB (abs_nonneg y)
  have h2 : |y|/A ≤ d*(|y|/B) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ha hb]
    linarith
  rw [← add_le_add_iff_left (c/A)] at h2
  rw [← add_div] at h2
  exact (div_le_div_of_nonneg_right hx ha.le).trans h2

theorem b_little_o (hα : Balance α) :
    Tendsto (fun n : ℕ => db S n / (n : ℝ)^α) atTop (𝓝 0) := by
  have ht := (count_little_o S hα).comp (bStrict S).tendsto_atTop
  have h := (const_div hα 3).add (ht.abs.const_mul 8)
  rw [abs_zero,mul_zero,add_zero] at h
  refine dominates_zero h ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (0 : ℝ) < S.b n := by exact_mod_cast (show 0 < S.b n by have := bBound S n;omega)
  have h2 : (S.b n : ℝ) ≤ 8 * n := by exact_mod_cast
    (show S.b n ≤ 8*n by have := bTop S n; omega)
  have h3 := Real.rpow_le_rpow h1.le h2 hα.1.le
  rw [Real.mul_rpow (by norm_num) h0.le] at h3
  have h4 : (8 : ℝ)^α ≤ 8 := Real.rpow_le_self_of_one_le (by norm_num) hα.2.1.le
  have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h0.le α))
  apply rescale (by positivity) (by positivity) h5
  rw [abs_le]
  constructor <;> linarith [entry_formula S n,le_abs_self (F S (S.b n)),neg_le_abs (F S (S.b n)),
    abs_nonneg (F S (S.b n))]

theorem a_little_o (hα : Balance α) :
    Tendsto (fun n : ℕ => da S n / (n : ℝ)^α) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (const_div hα 4).add ((b_little_o S hα).abs.const_mul 2)
  rw [abs_zero,mul_zero,add_zero] at h
  refine dominates_zero h ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (2 : ℝ) * S.b n ≤ S.a (n+1) := by exact_mod_cast aLower S n
  have h2 : (S.a (n+1) : ℝ) ≤ 2 * S.b n + 1 := by exact_mod_cast aUpper S n
  have h3 : |da S (n+1)| ≤ 4+2*|db S n| := by
    rw [abs_le,da,Nat.cast_add,Nat.cast_one]
    have e := le_abs_self (db S n)
    have f := neg_le_abs (db S n)
    unfold db at *
    constructor <;> linarith
  have h4 : (n : ℝ)^α ≤ (↑(n+1 : ℕ) : ℝ)^α :=
    Real.rpow_le_rpow h0.le (by exact_mod_cast n.le_succ) hα.1.le
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)^α),
    abs_of_pos (by positivity : 0 < (↑(n+1 : ℕ) : ℝ)^α),← mul_div_assoc,← add_div]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h4).trans
    (div_le_div_of_nonneg_right h3 (by positivity))

theorem c_little_o (hα : Balance α) :
    Tendsto (fun n : ℕ => dc S n / (n : ℝ)^α) atTop (𝓝 0) := by
  have h := (a_little_o S hα).add (b_little_o S hα)
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [dc,da,db]
  rw [cEq,Nat.cast_add]
  ring

#print axioms Kimberling.count_little_o
#print axioms Kimberling.a_little_o
#print axioms Kimberling.b_little_o
#print axioms Kimberling.c_little_o

end Kimberling
