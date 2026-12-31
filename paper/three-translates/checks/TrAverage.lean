import TrFiber

/-! Interval averages of the losses, without a cardinality or support hypothesis on the rows. -/
namespace ThreeWindows
open Finset
noncomputable section

variable {n t : ℕ} {f : ℕ → ℝ}

theorem row_transfer (ht : 0 < t) (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h r : ℕ) {κ : ℝ} (hk : 2 ≤ κ)
    (hbulk : t * (κ * h + loss n f 1 h) ≤ (h:ℝ) * mass n f) :
    κ * h * (1 - fiber n t (leak f t) r) ≤
      ∑ u ∈ range h, mismatch n t f u r := by
  have hn : 0 ≤ fiber n t (leak f t) r := by
    apply sum_nonneg
    intro x _
    split
    · exact mul_nonneg (hb _).1 (sub_nonneg.mpr (hb _).2)
    exact le_rfl
  rcases sparse_row ht stop hb r with h₀|h₀
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith only [hk]) (Nat.cast_nonneg _)) (sub_nonpos.mpr h₀))
      (sum_nonneg fun i _ => (mismatch_bounds stop hb t i r).1)
  have hw := le_of_mul_le_mul_left (hbulk.trans (strip_floor ht stop hb h r))
    (Nat.cast_pos.mpr ht)
  have hm := h₀.trans (mul_le_mul_of_nonneg_right hk hn)
  refine le_trans ?_ (sum_le_sum (s := range h) fun i _ => (mismatch_bounds stop hb t i r).2)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  unfold strip at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg h)]

theorem loss_average (ht : 0 < t) (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h : ℕ) {κ : ℝ} (hk : 2 ≤ κ)
    (hbulk : t * (κ * h + loss n f 1 h) ≤ (h:ℝ) * mass n f) :
    κ * h * (t - loss n f 1 t) ≤ ∑ u ∈ range h, loss n f 1 u := by
  have hs := sum_le_sum (s := range t) (fun r _ => row_transfer ht stop hb h r hk hbulk)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sum_comm] at hs
  have eq (v : ℕ → ℝ) : ∑ i ∈ range t, fiber n t v i = mass n v := by
    simpa only [Nat.zero_add] using fiber_cycle ht n v 0
  have em (u : ℕ) : ∑ i ∈ range t, mismatch n t f u i = loss n f 1 u := by
    simpa only [Nat.zero_add] using mismatch_cycle ht n f u 0
  have ek : mass n (leak f t) = loss n f 1 t := (loss_eq n f 1 t).symm
  simpa only [eq,em,ek] using hs

end
end ThreeWindows

#print axioms ThreeWindows.row_transfer
#print axioms ThreeWindows.loss_average
