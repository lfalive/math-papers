import Concave389

/-! The midpoint estimate and telescoping density term. -/
open Real Finset
namespace WoW389.Pri
noncomputable section

theorem mid_log {b : ℝ} (hb : 0 < b) :
    2*b*log (2*b) - 2*b ≤ (2*b)*log b := by
  rw [log_mul (by norm_num) hb.ne']
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) hb.le]

theorem mid_log' {a b m : ℝ} (ha : 0 < a) (hab : a ≤ b) (hm : m = (a+b)/2) :
    b*log b - b - (a*log a - a) ≤ (b-a)*log m := by
  have hp : 0 < m := by linarith
  let F := fun x : ℝ => x*log x - x*(1+log m) - (x-m)^2/(2*m)
  have hd : ∀ x ∈ Set.Ioi (0:ℝ), HasDerivAt F (log x - log m - (x/m - 1)) x := by
    intro x hx
    have h := (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).log hx.ne')).sub
      ((hasDerivAt_id' x).mul_const (1+log m))).sub
      ((((hasDerivAt_id' x).sub_const m).pow 2).div_const (2*m))
    change HasDerivAt F _ x at h
    convert h using 1
    have hz : x ≠ 0 := (show 0 < x from hx).ne'
    norm_num
    field_simp
    ring
  have h : AntitoneOn F (Set.Ioi (0:ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => log x - log m - (x/m-1))
      (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · rw [interior_Ioi]
      exact fun x hx => (hd x hx).hasDerivWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [← log_div hx.ne' hp.ne']
      exact sub_nonpos.mpr (log_le_sub_one_of_pos (div_pos hx hp))
  have z := h ha (ha.trans_le hab) hab
  have e : (a-m)^2 = (b-m)^2 := by rw [hm]; ring
  unfold F at z
  rw [e] at z
  linarith

def stair (N k : ℕ) := (k:ℝ)*log (level N k) - k
def midpoint (N k : ℕ) := ((k:ℝ)+1/2)/N

theorem stair_le {N : ℕ} (hn : 0 < N) (k : ℕ) :
    stair N (k+1) - stair N k ≤ log (midpoint N k) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hy : 0 < (k:ℝ)+1/2 := by positivity
  unfold stair midpoint level
  push_cast
  rw [log_div (by positivity) hp.ne',log_div hy.ne' hp.ne']
  by_cases ha : k = 0
  · have h := mid_log (show (0:ℝ) < 1/2 by norm_num)
    norm_num [ha] at h ⊢
    linarith
  · have hx : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    rw [log_div hx.ne' hp.ne']
    linarith only [mid_log' hx (show (k:ℝ) ≤ k+1 by linarith)
      (show (k:ℝ)+1/2 = (k+(k+1:ℝ))/2 by ring)]

theorem density_le {N h : ℕ} (hn : 0 < N) (hp : 1 ≤ h) (hc : h ≤ 3) (k : ℕ) :
    ((h:ℝ)+1) * midpoint N k ^ h ≤ N * step N h k := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  unfold step level midpoint
  obtain rfl|rfl|rfl : h = 1 ∨ h = 2 ∨ h = 3 := by omega
  all_goals norm_num; field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem stair_block {T : ℕ} (hT : 0 < T) (m j : ℕ) :
    stair (m*T) (j*T) = T * stair m j := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have h : level (m*T) (j*T) = level m j := by
    unfold level
    push_cast
    exact mul_div_mul_right _ _ ht.ne'
  unfold stair
  rw [h]
  push_cast
  ring

theorem sum_times {α : Type} [AddCommMonoid α] (m T : ℕ) (f : ℕ → α) :
    ∑ k ∈ range (m*T), f k = ∑ j ∈ range m, ∑ i ∈ range T, f (j*T+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem stair_sum {T : ℕ} (hT : 0 < T) (m j : ℕ) :
    ∑ i ∈ range T, (stair (m*T) (j*T+i+1) - stair (m*T) (j*T+i)) =
      T * (stair m (j+1) - stair m j) := by
  have h := sum_range_sub (fun i => stair (m*T) (j*T+i)) T
  simp only [← add_assoc,add_zero] at h
  rw [h,← Nat.succ_mul,stair_block hT,stair_block hT,mul_sub]

#print axioms stair_sum
#print axioms density_le
end
end WoW389.Pri
