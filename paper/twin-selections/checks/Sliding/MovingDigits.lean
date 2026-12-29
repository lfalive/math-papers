import AffinePhase

namespace Sliding
open Finset

/-- A lower bound for the gap between the new weight and every older signed sum. -/
theorem room (w : ℕ → ℝ) (n : ℕ) (h : 0 < w 0)
    (hs : ∀ i < n, 2*w i < w (i+1)) :
    (∑ i ∈ range n, w i) < w n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [sum_range_succ]
    have hn := ih (fun i hi => hs i (by omega))
    linarith [hs n (by omega)]

theorem positive (w : ℕ → ℝ) (n : ℕ) (h : 0 < w 0)
    (hs : ∀ i < n, 2*w i < w (i+1)) : 0 < w n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    linarith [ih (fun i hi => hs i (by omega)), hs n (by omega)]

/-- Read a signed word from its last nonzero digit, after all perturbations. -/
theorem terminal (w : ℕ → ℝ) (e : ℕ → ℤ) (n : ℕ)
    (h : 0 < w 0) (hs : ∀ i < n, 2*w i < w (i+1))
    (he : ∀ i ≤ n, |e i| ≤ 1) (hn : e n ≠ 0) :
    0 < |∑ i ∈ range (n+1), (e i:ℝ)*w i| ∧
      |∑ i ∈ range (n+1), (e i:ℝ)*w i| < 2*w n := by
  have hb : |∑ i ∈ range n, (e i:ℝ)*w i| < w n := by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
    refine lt_of_le_of_lt (sum_le_sum ?_) (room w n h hs)
    intro i hi
    have hle : |(e i:ℝ)| ≤ 1 := by exact_mod_cast he i (le_of_lt (mem_range.mp hi))
    have hpos := positive w i h fun j hj => hs j (lt_trans hj (mem_range.mp hi))
    rw [abs_mul,abs_of_pos hpos]
    exact mul_le_of_le_one_left hpos.le hle
  have hh := abs_lt.mp hb
  rw [sum_range_succ]
  rcases show e n = 1 ∨ e n = -1 by have := abs_le.mp (he n le_rfl); omega with hp|hp
  · rw [hp,Int.cast_one,one_mul,abs_of_pos (by linarith : 0 <
        (∑ i ∈ range n, (e i:ℝ)*w i) + w n)]
    constructor <;> linarith
  rw [hp,Int.cast_neg,Int.cast_one,neg_one_mul,abs_of_neg (by linarith :
        (∑ i ∈ range n, (e i:ℝ)*w i) + -w n < 0)]
  constructor <;> linarith

end Sliding
#print axioms Sliding.room
#print axioms Sliding.positive
#print axioms Sliding.terminal
