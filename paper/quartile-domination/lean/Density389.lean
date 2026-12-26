import Trap389

/-! Logarithmic supporting inequalities for a priority block. -/
open Finset Real
namespace WoW389.Pri
noncomputable section
variable {m T j h N k : ℕ} {V : Type} (F : Finset V) (s l : V → ℕ)

def unitBase (q : ℝ) (h N k : ℕ) :=
  q * (1 + log (((h:ℝ)+1)/q) + h * (stair N (k+1) - stair N k))

def unitGain (h N k : ℕ) :=
  step N h k * ∏ v ∈ F, gain (s v) (l v) (level N (k+1))

theorem unit_nn (h N k : ℕ) (hk : k < N) : 0 ≤ unitGain F s l h N k := by
  have hc := top_mem (⟨k,hk⟩ : Fin N)
  exact mul_nonneg (step_nn _ _ _) (prod_nonneg fun _ _ => gain_nn _ _ hc.1 hc.2)

theorem density {q : ℝ} (hq : 0 ≤ q) (hp : 1 ≤ h) (hc : h ≤ 3) (hk : k+1 < N)
    (hs : ∀ v ∈ F, 0 < s v ∨ 2 ≤ l v) :
    unitBase q h N k - ∑ v ∈ F, q * loss (s v) (l v) N (k+1) ≤
      N * unitGain F s l h N k := by
  have hn : 0 < N := Nat.zero_lt_of_lt hk
  rcases hq.eq_or_lt with hq|hq
  · rw [← hq]
    simpa [unitBase] using mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
      (unit_nn F s l h N k (Nat.lt_of_succ_lt hk))
  let P := ∏ v ∈ F, gain (s v) (l v) (level N (k+1))
  have hy : ∀ v ∈ F, 0 < gain (s v) (l v) (level N (k+1)) :=
    fun v hv => (gain_good _ _ (hs v hv)).1 _ (level_mem hk)
  have hP : 0 < P := prod_pos hy
  have hm : 0 < midpoint N k := by unfold midpoint; positivity
  have hr : 0 < ((h:ℝ)+1)/q := by positivity
  have hz := log_le_sub_one_of_pos (mul_pos (mul_pos hr (pow_pos hm h)) hP)
  rw [log_mul (mul_pos hr (pow_pos hm h)).ne' hP.ne',
    log_mul hr.ne' (pow_pos hm h).ne',log_pow] at hz
  have hst := mul_le_mul_of_nonneg_left (stair_le hn k) (Nat.cast_nonneg (α := ℝ) h)
  have ha : 1 + log (((h:ℝ)+1)/q) + h * (stair N (k+1) - stair N k) + log P ≤
      ((h:ℝ)+1)/q * midpoint N k ^ h * P := by linarith only [hz,hst]
  have hb := mul_le_mul_of_nonneg_left ha hq.le
  have he : q * (((h:ℝ)+1)/q * midpoint N k ^ h * P) =
      (((h:ℝ)+1) * midpoint N k ^ h) * P := by field_simp
  rw [he] at hb
  have hd := hb.trans (mul_le_mul_of_nonneg_right (density_le hn hp hc k) hP.le)
  unfold unitBase loss unitGain
  simp only [← mul_sum,sum_neg_distrib,mul_neg,sub_neg_eq_add,← mul_add]
  rw [← Real.log_prod (fun v hv => (hy v hv).ne'),← mul_assoc]
  exact hd

variable (Q : ℕ → ℕ → ℝ) (a : V → ℕ)

theorem block {q : ℝ} (hq : 0 ≤ q) (hp : 1 ≤ h) (hc : h ≤ 3)
    (hj : j+1 < m) (hT : 0 < T) (hs : ∀ v ∈ F, 0 < s v ∨ 2 ≤ l v)
    (ha : ∀ v ∈ F, q ≤ Q (a v) j) :
    T * unitBase q h m j - ∑ v ∈ F, Q (a v) j * toll (s v) (l v) m T j ≤
      ((m:ℝ)*T) * ∑ i ∈ range T, unitGain F s l h (m*T) (j*T+i) := by
  have hn : (j+1)*T < m*T := Nat.mul_lt_mul_of_pos_right hj hT
  have hk : ∀ i ∈ range T, j*T+i+1 < m*T := by
    intro i hi
    simp only [mem_range] at hi
    rw [Nat.succ_mul] at hn
    omega
  have hd := sum_le_sum (s := range T) fun i hi => density F s l hq hp hc (hk i hi) hs
  rw [sum_sub_distrib,← mul_sum,Nat.cast_mul] at hd
  refine le_trans ?_ hd
  apply sub_le_sub
  · unfold unitBase
    rw [← mul_sum,sum_add_distrib,← mul_sum,stair_sum hT,sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · rw [sum_comm]
    apply sum_le_sum
    intro v hv
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (loss_sum hT hj (hs v hv)) hq).trans
      (mul_le_mul_of_nonneg_right (ha v hv) (toll_nn _ _ _ hj))

#print axioms block
end
end WoW389.Pri
