import TrLoss

/-! Pick one movable window. The two end windows each have multiplicity p. -/
open Finset
namespace ThreeWindows
noncomputable section

theorem block_sum {d : ℕ → ℝ} (sub : ∀ i j, d (i+j) ≤ d i + d j)
    (T j : ℕ) :
    2 * (∑ t ∈ range (j*T), d (t+1)) ≤
      2 * j * (∑ t ∈ range T, d (t+1)) + j * ((j:ℝ)-1) * T * d T := by
  induction j with
  | zero => simp
  | succ j h =>
    have h₁ : (∑ t ∈ range (j*T), d (T+t+1)) ≤
        (j:ℝ) * T * d T + ∑ t ∈ range (j*T), d (t+1) := by
      have hh := sum_le_sum (s := range (j*T)) (fun t _ => sub T (t+1))
      simpa only [← Nat.add_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        Nat.cast_mul] using hh
    rw [Nat.succ_mul, Nat.add_comm (j*T), sum_range_add, Nat.cast_succ]
    linarith only [h,h₁]

theorem triangle_choice {n : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ C) (p T : ℕ) :
    ∃ i ≤ T, 2 * ((p:ℝ)+1) * T * (C * mass n f) ≤
      (mass n f)^2 + ((p:ℝ)+1) * ((T:ℝ)+1) *
        (p * loss n f C T + loss n f C i + loss n f C (T-i)) := by
  let d := loss n f C
  let H := C * mass n f
  let S := mass n f
  let w := fun i => p * d T + d i + d (T-i)
  obtain ⟨i,hi,top⟩ := exists_max_image (range (T+1)) w (nonempty_range_iff.mpr (by omega))
  have h₁ := sum_le_card_nsmul (range (T+1)) w (w i) top
  have rev : (∑ t ∈ range (T+1), d (T-t)) = ∑ t ∈ range (T+1), d t := by
    simpa using sum_range_reflect d (T+1)
  simp only [w, sum_add_distrib, rev, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h₁
  rw [sum_range_succ'] at h₁
  have h₂ := block_sum (loss_add stop hb) T (p+1)
  have h₃ := corr_total stop (fun x => (hb x).1) ((p+1)*T)
  have h₄ : ∑ t ∈ range ((p+1)*T), d (t+1) =
      ((p:ℝ)+1)*T*H - ∑ t ∈ range ((p+1)*T), autocorr n f (t+1) := by
    simp only [d,loss,H,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,
      Nat.cast_succ]
  change 2 * (∑ t ∈ range ((p+1)*T), d (t+1)) ≤ _ at h₂
  rw [h₄] at h₂
  simp only [Nat.cast_succ] at h₂
  have h₅ : 0 ≤ ((p:ℝ)+1) * (2 * d 0 + p * d T) := by
    have h0 : 0 ≤ d 0 := loss_nonneg _ hb _
    have ht : 0 ≤ d T := loss_nonneg _ hb _
    positivity
  refine ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), ?_⟩
  unfold d H at *
  linarith only [h₂,h₃,h₅,mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ (p:ℝ)+1)]

end
end ThreeWindows

#print axioms ThreeWindows.block_sum
#print axioms ThreeWindows.triangle_choice
