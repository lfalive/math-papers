import BAtom

open MeasureTheory Real Set
noncomputable section
namespace Bank

variable {g : ℝ → ℝ} {j k : ℕ} {τ : ℝ}

lemma Mark.int (h : Mark g) : Integrable g :=
  h.cont.integrable_of_hasCompactSupport h.compact

lemma Mark.avg_int (h : Mark g) : Integrable (fun t => t * g t) :=
  (continuous_id.mul h.cont).integrable_of_hasCompactSupport h.compact.mul_left

lemma Mark.mom_int (h : Mark g) : Integrable (fun t => t * g t ^ 2) := by
  apply (continuous_id.mul (h.cont.pow 2)).integrable_of_hasCompactSupport
  simp only [sq]
  exact h.compact.mul_right.mul_left

lemma Mark.mean_nn (h : Mark g) : 0 ≤ mean g := by
  refine integral_nonneg fun t => ?_
  by_cases ht : g t = 0
  · simp [ht]
  · exact mul_nonneg (h.pos ht).le (h.nn t)

lemma Mark.moment_nn (h : Mark g) : 0 ≤ moment g := by
  refine integral_nonneg fun t => ?_
  by_cases ht : g t = 0
  · simp [ht]
  · exact mul_nonneg (h.pos ht).le (sq_nonneg _)

lemma normSq_nn (g : ℝ → ℝ) : 0 ≤ normSq g := integral_nonneg fun _ => sq_nonneg _

def ramp (τ s : ℝ) := max (τ-s) 0
def decay (k j : ℕ) := max (1 - (j:ℝ)/k) 0

def trial (g : ℝ → ℝ) (τ : ℝ) (k : ℕ) : Series :=
  fun j x => (-1:ℝ)^j * (decay k j * ramp τ (len x)) * atom g j x

lemma decay_nn (k j : ℕ) : 0 ≤ decay k j := le_max_right _ _

lemma decay_le (k j : ℕ) : decay k j ≤ 1 :=
  max_le (sub_le_self _ (by positivity)) zero_le_one

lemma decay_step (hk : 0 < k) (j : ℕ) :
    decay k (j+1) ≤ decay k j ∧ decay k j - decay k (j+1) ≤ 1 / (k:ℝ) := by
  have h : (0:ℝ) ≤ 1 / k := by positivity
  unfold decay
  rw [Nat.cast_add,Nat.cast_one,add_div]
  constructor
  · exact max_le_max (by linarith) le_rfl
  · rcases le_total ((j:ℝ)/k) 1 with hh|hh
    · rw [max_eq_left (sub_nonneg.mpr hh)]
      linarith only [le_max_left (1 - (j / (k:ℝ)+1/k)) 0]
    · rw [max_eq_right (sub_nonpos.mpr hh)]
      linarith only [h,le_max_right (1 - (j / (k:ℝ)+1/k)) 0]

lemma trial_end (g : ℝ → ℝ) (τ : ℝ) (hk : 0 < k) : trial g τ k (k+1) = 0 := by
  have h : 1 ≤ ((k+1:ℕ) : ℝ) / k := (le_div_iff₀ (by positivity : (0:ℝ)<k)).mpr (by simp)
  funext x
  simp only [trial,decay,max_eq_right (sub_nonpos.mpr h),zero_mul,mul_zero,Pi.zero_apply]

lemma trial_profile (h : Mark g) (τ : ℝ) (k j : ℕ) : Profile τ (trial g τ k j) := by
  constructor
  · have ha := h.atom_cont j
    unfold trial ramp len
    fun_prop
  · exact (h.atom_compact j).mul_left
  · intro σ x
    unfold trial atom len
    rw [Equiv.sum_comp σ x, Equiv.prod_comp σ (fun i => g (x i))]
  · intro x hx
    have ha : atom g j x ≠ 0 := right_ne_zero_of_mul hx
    refine ⟨fun i => h.pos (atom_ne ha i), ?_⟩
    by_contra! hle
    exact hx (by simp [trial,ramp,max_eq_right (sub_nonpos.mpr hle)])

end Bank
