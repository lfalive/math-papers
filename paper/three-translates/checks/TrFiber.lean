import TrPeak

/-! Directed discrepancies of residue class totals are paid for by one loss. -/
namespace ThreeWindows
open Finset
noncomputable section

variable {n t : ℕ} {f : ℕ → ℝ}

theorem fiber_cycle (ht : 0 < t) (n : ℕ) (f : ℕ → ℝ) (r : ℕ) :
    (∑ i ∈ range t, fiber n t f (r+i)) = mass n f := by
  induction r with
  | zero =>
    simp only [Nat.zero_add,fiber]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single_of_mem (x%t) (mem_range.mpr (Nat.mod_lt _ ht)),Nat.mod_mod,ite_eq_left rfl]
    intro i hi he
    rw [Nat.mod_eq_of_lt (mem_range.mp hi),ite_eq_right (Ne.symm he)]
  | succ r ih =>
    let F := fun i => fiber n t f (r+i)
    have h := sum_range_succ' F t
    rw [sum_range_succ] at h
    have e : F t = F 0 := by simp only [F,fiber,Nat.add_mod_right,Nat.add_zero]
    rw [e] at h
    rw [← ih]
    simp only [Nat.succ_add,← Nat.add_succ r]
    exact (add_right_cancel h).symm

def mismatch (n t : ℕ) (f : ℕ → ℝ) (h r : ℕ) : ℝ :=
  fiber n t f (r+h) - fiber n t (fun x => f x * f (x+h)) r

theorem mismatch_cycle (ht : 0 < t) (n : ℕ) (f : ℕ → ℝ) (h r : ℕ) :
    ∑ i ∈ range t, mismatch n t f h (r+i) = loss n f 1 h := by
  simp only [mismatch, Nat.add_right_comm r _ h, sum_sub_distrib,
    fiber_cycle ht,loss,one_mul,autocorr,mass]

theorem mismatch_bounds (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t h r : ℕ) :
    0 ≤ mismatch n t f h r ∧
    fiber n t f (r+h) - fiber n t f r ≤ mismatch n t f h r := by
  let v (x : ℕ) : ℝ := if x%t = (r+h)%t then f x else 0
  have hv : Stops n v := fun x hx => by simp [v, stop x hx]
  have hp (x) : 0 ≤ v x := by unfold v; split; exact (hb x).1; exact le_rfl
  constructor
  · apply sub_nonneg.mpr
    refine le_trans ?_ (shift_mass_le hv hp h n)
    apply sum_le_sum
    intro x _
    by_cases hx : x%t = r%t
    · have he : (h+x)%t = (r+h)%t := by
        rw [Nat.add_comm h]
        exact Nat.ModEq.add_right h hx
      unfold v
      rw [ite_eq_left hx,ite_eq_left he,Nat.add_comm h x]
      exact mul_le_of_le_one_left (hb _).1 (hb _).2
    rw [ite_eq_right hx]
    exact hp _
  apply sub_le_sub_left
  apply sum_le_sum
  intro x _
  split
  · exact mul_le_of_le_one_right (hb _).1 (hb _).2
  exact le_rfl

def strip (n t : ℕ) (f : ℕ → ℝ) (h r : ℕ) : ℝ :=
  ∑ i ∈ range h, fiber n t f (r+i)

theorem strip_increase (ht : 0 < t) (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h r : ℕ) {l : ℕ} (hl : l ≤ t) :
    strip n t f h (r+l) - strip n t f h r ≤ loss n f 1 h := by
  have he := sum_range_add (fun i => fiber n t f (r+i)) l h
  rw [Nat.add_comm l h,sum_range_add] at he
  simp only [←Nat.add_assoc] at he
  refine le_trans (b := ∑ i ∈ range l,
    (fiber n t f (r+i+h) - fiber n t f (r+i))) ?_ ?_
  · rw [sum_sub_distrib]
    simp only [strip,Nat.add_right_comm r _ h]
    linarith only [he]
  rw [← mismatch_cycle ht n f h r]
  refine le_trans (sum_le_sum (s := range l) fun i _ => (mismatch_bounds stop hb t h (r+i)).2) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun i _ _ =>
    (mismatch_bounds stop hb t h (r+i)).1)

theorem strip_floor (ht : 0 < t) (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h r : ℕ) :
    (h:ℝ) * mass n f ≤ t * (strip n t f h r + loss n f 1 h) := by
  have he : ∑ l ∈ range t, strip n t f h (r+l) = (h:ℝ)*mass n f := by
    unfold strip
    rw [sum_comm]
    simp only [Nat.add_right_comm r, fiber_cycle ht, sum_const,card_range,nsmul_eq_mul]
  rw [← he]
  apply le_trans (sum_le_card_nsmul _ _ (strip n t f h r + loss n f 1 h) ?_) (by rw [card_range,nsmul_eq_mul])
  intro i hi
  linarith only [strip_increase ht stop hb h r (mem_range.mp hi).le]

end
end ThreeWindows

#print axioms ThreeWindows.fiber_cycle
#print axioms ThreeWindows.mismatch_cycle
#print axioms ThreeWindows.mismatch_bounds
#print axioms ThreeWindows.strip_increase
#print axioms ThreeWindows.strip_floor
