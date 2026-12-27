import BError

open MeasureTheory Real Finset
noncomputable section
namespace Bank

variable {g : ℝ → ℝ} {j k : ℕ} {l d τ : ℝ}

def total (g : ℝ → ℝ) (l : ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), coef l j * normSq g ^ j

def retained (g : ℝ → ℝ) (l : ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), coef l j * decay k j * normSq g ^ j

lemma total_pos (hl : 0 ≤ l) (g : ℝ → ℝ) (k : ℕ) : 0 < total g l k := by
  apply sum_pos' (fun j _ => mul_nonneg (coef_nonneg hl j) (pow_nonneg (normSq_nn g) j))
  exact ⟨0,by simp,by simp [coef]⟩

lemma bound_shift (a b : ℕ → ℝ) (ha : a 0 = 0) (hb : 0 ≤ b k)
    (hab : ∀ i, a (i+1) ≤ b i) :
    ∑ i ∈ range (k+1), a i ≤ ∑ i ∈ range (k+1), b i := by
  rw [sum_range_succ' a,sum_range_succ b,ha]
  exact add_le_add (sum_le_sum (fun i _ => hab i)) hb

lemma loss (hl : 0 ≤ l) (g : ℝ → ℝ) (hk : 0 < k) :
    (k:ℝ) * (total g l k - retained g l k) ≤ l * normSq g * total g l k := by
  unfold total retained
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  apply bound_shift
  · simp [decay]
  · have := normSq_nn g
    have := coef_nonneg hl k
    positivity
  intro i
  have hc := coef_nonneg hl (i+1)
  have hn := pow_nonneg (normSq_nn g) (i+1)
  have hr : (k:ℝ) * (1-decay k (i+1)) ≤ (i+1:ℝ) := by
    apply le_trans (b := k * (((i+1:ℕ) : ℝ)/k))
    · have ha : 1-(((i+1:ℕ) : ℝ)/k) ≤ decay k (i+1) := le_max_left _ _
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
    push_cast
    exact le_rfl
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hr (mul_nonneg hc hn)).trans_eq ?_)
  · ring
  · rw [pow_succ,← mul_assoc,← coef_step]
    ring

lemma used_load (hl : 0 ≤ l) (h : Mark g) (hk : 0 < k) :
    (∑ j ∈ range (k+1), coef l j * decay k j * load g j) ≤
    l * moment g * retained g l k := by
  unfold retained
  rw [mul_sum]
  apply bound_shift
  · simp [load_zero]
  · exact mul_nonneg (mul_nonneg hl h.moment_nn)
      (mul_nonneg (mul_nonneg (coef_nonneg hl k) (decay_nn _ _)) (pow_nonneg (normSq_nn g) _))
  intro i
  rw [load_succ h]
  have he := mul_le_mul_of_nonneg_right (decay_step hk i).1
    (mul_nonneg (mul_nonneg (mul_nonneg hl (coef_nonneg hl i)) h.moment_nn)
      (pow_nonneg (normSq_nn g) i))
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · rw [coef_step]
    ring
  · ring

lemma energy_lower (h : Mark g) (hd : 0 ≤ d) (k j : ℕ) (τ : ℝ) :
    (2*d*τ*decay k j - d^2) * normSq g ^ j - 2*d*decay k j * load g j ≤
      energy (trial g τ k j) := by
  rw [← energy_atom]
  unfold load energy
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
    ((h.atom_sq j).const_mul _) ((h.len_int j).const_mul _)]
  apply integral_mono (((h.atom_sq j).const_mul _).sub ((h.len_int j).const_mul _))
    (trial_profile h _ _ _).square_integrable
  intro x
  change (2*d*τ*decay k j - d^2)*atom g j x^2 -
      2*d*decay k j*(len x * atom g j x^2) ≤ trial g τ k j x^2
  unfold trial
  rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  simp only [neg_sq,one_pow,one_mul]
  rw [← mul_assoc (2*d*decay k j) (len x),← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh : τ-len x ≤ ramp τ (len x) := le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hd (decay_nn k j)),
    sq_nonneg (decay k j * ramp τ (len x)-d)]

end Bank
