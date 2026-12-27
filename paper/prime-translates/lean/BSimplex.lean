import BPerm

open MeasureTheory Set Real
noncomputable section

namespace Bank

variable {n : ℕ} {τ : ℝ} {f : Point (n+1) → ℝ}

lemma slice (hf : Profile τ f) (x : Point n) :
    (T f x)^2 ≤ cost n * ∫ t : ℝ, weight τ f 0 (append n (t,x)) := by
  let g : ℝ → ℝ := fun t => f (Fin.cons t x)
  have hg : Continuous g := by
    apply hf.cont.comp
    exact Continuous.finCons (A:=fun _ : Fin (n+1) => ℝ) continuous_id continuous_const
  have hl (t : ℝ) : len (j:=n+1) (Fin.cons t x) = t + len x := by
    simp [len,Fin.sum_univ_succ]
  have gs (t : ℝ) (h : g t ≠ 0) : 0 < t ∧ t < τ-len x := by
    obtain ⟨h1,h2⟩ := hf.supp _ h
    refine ⟨by simpa using h1 0,?_⟩
    rw [hl] at h2
    linarith
  refine (fibre n hg gs).trans_eq ?_
  congr 1
  congr 1
  funext t
  simp only [weight,append_apply,hl,Fin.cons_zero,g,Nat.cast_add,Nat.cast_one]
  ring

/-- The symmetric simplex inequality of Polymath8b, with general total budget. -/
theorem simplex (hf : Profile τ f) :
    energy (T f) ≤ cost n * (τ * energy f) := by
  let W := fun z : ℝ × Point n => weight τ f 0 (append n z)
  have hi : Integrable W (volume.prod volume) :=
    (append_vol n).integrable_comp_of_integrable (hf.weight 0)
  rw [← weight_average hf 0, ← (append_vol n).integral_comp' (weight τ f 0)]
  change energy (T f) ≤ cost n * ∫ z, W z ∂volume.prod volume
  rw [integral_prod_symm W hi, ← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => sq_nonneg _))
    (hi.integral_prod_right.const_mul _) (Filter.Eventually.of_forall (slice hf))

end Bank
