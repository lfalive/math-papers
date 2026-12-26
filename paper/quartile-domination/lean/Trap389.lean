import Stair389

/-! Trapezoidal estimates adapted to the right endpoints of a refined grid. -/
open Finset Real
namespace WoW389.Pri
noncomputable section
variable {m T j s l : ℕ}

def loss (s l m j : ℕ) := -log (gain s l (level m j))
def toll (s l m T j : ℕ) := (T+1:ℝ) * (loss s l m j + loss s l m (j+1)) / 2

theorem level_mem (hj : j < m) : level m j ∈ Set.Ico (0:ℝ) 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  exact ⟨level_nn _ _,(div_lt_one hm).mpr (by exact_mod_cast hj)⟩

theorem loss_nn (s l : ℕ) (hj : j < m) : 0 ≤ loss s l m j := by
  have hx := level_mem hj
  have hu := (two_mem (sq_nonneg (level m j)) (pow_le_one₀ hx.1 hx.2.le) l).1
  have hy : 0 ≤ two (level m j ^ 2) l := (pow_nonneg (sq_nonneg _) _).trans hu
  exact neg_nonneg.mpr (log_nonpos (gain_nn _ _ hx.1 hx.2.le)
    (sub_le_self _ (mul_nonneg (pow_nonneg hx.1 _) hy)))

theorem toll_nn (s l T : ℕ) (hj : j+1 < m) : 0 ≤ toll s l m T j :=
  div_nonneg (mul_nonneg (by positivity)
    (add_nonneg (loss_nn _ _ (by omega)) (loss_nn _ _ hj))) (by norm_num)

theorem level_split {i : ℕ} (hT : 0 < T) (hm : 0 < m) :
    (1-level T (i+1))*level m j + level T (i+1)*level m (j+1) =
      level (m*T) (j*T+i+1) := by
  unfold level
  push_cast
  field_simp
  ring

theorem loss_le (hT : 0 < T) (hj : j+1 < m) (hs : 0 < s ∨ 2 ≤ l)
    {i : ℕ} (hi : i < T) :
    loss s l (m*T) (j*T+i+1) ≤
      (1-level T (i+1)) * loss s l m j + level T (i+1) * loss s l m (j+1) := by
  have hh : 0 < (T:ℝ) := by exact_mod_cast hT
  have ha : 0 ≤ 1 - level T (i+1) := sub_nonneg.mpr
    ((div_le_one hh).mpr (by exact_mod_cast hi))
  have h := (gain_good s l hs).2.2 (level_mem (Nat.lt_of_succ_lt hj)) (level_mem hj)
    ha (level_nn _ _) (sub_add_cancel _ _)
  simp only [smul_eq_mul,level_split hT (Nat.zero_lt_of_lt hj)] at h
  unfold loss
  linarith

theorem sum_levels (hT : 0 < T) : ∑ i ∈ range T, level T (i+1) = ((T:ℝ)+1)/2 := by
  have h : ∑ i ∈ range T, ((i+1:ℕ):ℝ) = T*(T+1:ℝ)/2 := by
    induction T with
    | zero => simp
    | succ T ih =>
      cases T with
      | zero => norm_num
      | succ T =>
        rw [sum_range_succ,ih (Nat.succ_pos _)]
        push_cast
        ring
  unfold level
  simp only [div_eq_mul_inv,← sum_mul,h]
  field_simp

theorem loss_sum (hT : 0 < T) (hj : j+1 < m) (hs : 0 < s ∨ 2 ≤ l) :
    ∑ i ∈ range T, loss s l (m*T) (j*T+i+1) ≤ toll s l m T j := by
  refine (sum_le_sum fun i hi => loss_le hT hj hs (mem_range.mp hi)).trans ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,sum_levels hT,
    sum_const,card_range,nsmul_eq_mul,mul_one]
  unfold toll
  linarith only [loss_nn s l (Nat.lt_of_succ_lt hj)]

#print axioms loss_sum
end
end WoW389.Pri
