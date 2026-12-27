import BDensity

open MeasureTheory Real
noncomputable section
namespace Bank

variable {g : ℝ → ℝ} {j k : ℕ} {s τ : ℝ}

def shifted (g : ℝ → ℝ) (τ s : ℝ) := ∫ t, ramp τ (t+s) * g t

lemma ramp_err (h : Mark g) (s τ : ℝ) :
    0 ≤ ramp τ s - shifted g τ s ∧ ramp τ s - shifted g τ s ≤ mean g := by
  have hi : Integrable (fun t => ramp τ (t+s) * g t) := by
    have hc : Continuous (fun t => ramp τ (t+s)) := by unfold ramp; fun_prop
    exact (hc.mul h.cont).integrable_of_hasCompactSupport h.compact.mul_left
  have hc := h.int.const_mul (ramp τ s)
  have hs : ramp τ s - shifted g τ s =
      ∫ t, (ramp τ s * g t - ramp τ (t+s) * g t) := by
    rw [integral_sub hc hi,integral_const_mul,h.one,mul_one]
    rfl
  rw [hs]
  constructor
  · refine integral_nonneg fun t => sub_nonneg.mpr ?_
    by_cases ht : g t = 0
    · simp [ht]
    · have := h.pos ht
      exact mul_le_mul_of_nonneg_right (max_le_max (by linarith) le_rfl) (h.nn t)
  · refine integral_mono (hc.sub hi) h.avg_int (fun t => ?_)
    change ramp τ s * g t - ramp τ (t+s) * g t ≤ t * g t
    rw [← sub_mul]
    by_cases ht : g t = 0
    · simp [ht]
    have := h.pos ht
    apply mul_le_mul_of_nonneg_right _ (h.nn t)
    unfold ramp
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (τ-(t+s)) 0])
      (by linarith [le_max_right (τ-(t+s)) 0])

lemma decayed_err (h : Mark g) (hs : 0 ≤ s) (ht : 0 ≤ τ) (hk : 0 < k) (j : ℕ) :
    0 ≤ decay k j * ramp τ s - decay k (j+1) * shifted g τ s ∧
    decay k j * ramp τ s - decay k (j+1) * shifted g τ s ≤ mean g + τ / k := by
  have h₁ := ramp_err h s τ
  have h₂ := decay_step hk j
  have hp : 0 ≤ ramp τ s := le_max_right _ _
  have hb : ramp τ s ≤ τ := max_le (sub_le_self _ hs) ht
  have hr : 0 ≤ decay k j - decay k (j+1) := sub_nonneg.mpr h₂.1
  rw [show decay k j * ramp τ s - decay k (j+1) * shifted g τ s =
      decay k (j+1) * (ramp τ s - shifted g τ s) + (decay k j - decay k (j+1)) * ramp τ s by ring]
  refine ⟨add_nonneg (mul_nonneg (decay_nn _ _) h₁.1) (mul_nonneg hr hp),?_⟩
  apply add_le_add
  · exact (mul_le_mul (decay_le _ _) h₁.2 h₁.1 zero_le_one).trans_eq (one_mul _)
  · exact (mul_le_mul h₂.2 hb hp (by positivity)).trans_eq (by ring)

lemma trial_T (g : ℝ → ℝ) (τ : ℝ) (k : ℕ) (x : Point j) :
    T (trial g τ k (j+1)) x =
      -((-1:ℝ)^j) * (decay k (j+1) * shifted g τ (len x)) * atom g j x := by
  have hl (t : ℝ) : len (j:=j+1) (Fin.cons t x) = t + len x := by
    simp [len,Fin.sum_univ_succ]
  unfold T trial shifted
  simp only [hl,flat,pow_succ]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
  congr 1
  funext t
  ring

lemma trial_error (h : Mark g) (ht : 0 ≤ τ) (hk : 0 < k) (j : ℕ) :
    energy (trial g τ k j + T (trial g τ k (j+1))) ≤
      (mean g + τ/k)^2 * normSq g ^ j := by
  rw [← energy_atom]
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono (admissible_sq (trial_profile h _ _ _) (trial_profile h _ _ _))
    ((h.atom_sq j).const_mul _)
  intro x
  simp only [trial_T]
  unfold trial
  by_cases ha : atom g j x = 0
  · simp [ha]
  have hs : 0 ≤ len x := Finset.sum_nonneg fun i _ => (h.pos (atom_ne ha i)).le
  have he := decayed_err h hs ht hk j
  rw [← add_mul,neg_mul,← sub_eq_add_neg,← mul_sub,mul_pow,mul_pow,← pow_mul,
    Nat.mul_comm,pow_mul]
  norm_num
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.1 he.2 2) (sq_nonneg _)

end Bank
