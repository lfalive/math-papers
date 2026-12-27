import BSimplex

open MeasureTheory Set Real
noncomputable section

namespace Bank

variable {n : ℕ} {τ : ℝ} {f : Point (n+1) → ℝ}

lemma Profile.T_int (hf : Profile τ f) : Integrable (T f) := by
  have hi : Integrable (fun z : ℝ × Point n => f (append n z)) (volume.prod volume) :=
    (append_vol n).integrable_comp_of_integrable
      (hf.cont.integrable_of_hasCompactSupport hf.compact)
  unfold T
  simpa only [append_apply] using! hi.integral_prod_right

lemma Profile.T_sq (hf : Profile τ f) : Integrable (fun x => T f x ^ 2) := by
  have hi : Integrable (fun z : ℝ × Point n => Bank.weight τ f 0 (append n z)) (volume.prod volume) :=
    (append_vol n).integrable_comp_of_integrable (hf.weight 0)
  refine (hi.integral_prod_right.const_mul (cost n)).mono'
    (hf.T_int.aestronglyMeasurable.pow 2) ?_
  filter_upwards with x
  simpa only [norm_of_nonneg (sq_nonneg (T f x))] using slice hf x

lemma admissible_sq {g : Point n → ℝ} (hg : Profile τ g) (hf : Profile τ f) :
    Integrable (fun x => (g x + T f x)^2) := by
  refine ((hg.square_integrable.add hf.T_sq).const_mul 2).mono'
    ((hg.cont.aestronglyMeasurable.add hf.T_int.aestronglyMeasurable).pow 2) ?_
  filter_upwards with x
  rw [norm_of_nonneg (sq_nonneg _)]
  change _ ≤ 2 * (g x ^ 2 + T f x ^ 2)
  nlinarith [sq_nonneg (g x - T f x)]

lemma adjacent {g : Point n → ℝ} (hg : Profile τ g) (hf : Profile τ f)
    (r : ℝ) (hr : r ≤ 1) :
    r*(1-r)*energy g ≤ r*energy (g + T f) + (1-r)*(cost n * (τ * energy f)) := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (simplex hf) (sub_nonneg.mpr hr)))
  unfold energy
  simp only [Pi.add_apply]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((admissible_sq hg hf).const_mul r) (hf.T_sq.const_mul (1-r))]
  refine integral_mono (hg.square_integrable.const_mul _)
    (((admissible_sq hg hf).const_mul _).add (hf.T_sq.const_mul _)) ?_
  intro x
  change r*(1-r)*g x^2 ≤ r*(g x + T f x)^2 + (1-r)*T f x^2
  nlinarith [sq_nonneg (r*g x + T f x)]

lemma cost_bound {n k : ℕ} (h : n ≤ k) :
    ((n:ℝ)+1)*cost n ≤ Real.log ((k:ℝ)+1) + 1 := by
  have hn : (n:ℝ) ≤ k := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity : 0 < (n:ℝ)+1) (add_le_add_left hn 1)
  by_cases hz : n=0
  · subst n
    simp [cost] at hl ⊢
    linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)+1)
  have h₂ : Real.log ((n:ℝ)+1) / n ≤ 1 := by rw [div_le_iff₀ hn']; linarith
  rw [cost,ite_eq_right_iff.mpr (fun e => (hz e).elim), add_mul,one_mul,mul_div_cancel₀ _ hn'.ne']
  linarith

end Bank
