import OpParts

/-! The row budget for a distance kernel whose successive drops are symmetric. -/
namespace OptimalShift
open Finset
noncomputable section

def gap (a b : ℕ) := (a-b)+(b-a)
def kernel (f : ℕ → ℝ) (a b : ℕ) := f (gap a b)
def drop (f : ℕ → ℝ) (i : ℕ) := f i - f (i+1)
def turn (f : ℕ → ℝ) (i : ℕ) := |drop f (i+1) - drop f i|
def off (A : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := if i=j then 0 else |A i j|

variable {f : ℕ → ℝ} {i j N n : ℕ}

theorem kernel_symm (f : ℕ → ℝ) (i j : ℕ) : kernel f i j = kernel f j i := by
  unfold kernel gap
  rw [Nat.add_comm]

theorem mixed_symm (f : ℕ → ℝ) (i j : ℕ) :
    mixed (kernel f) i j = mixed (kernel f) j i := by
  unfold mixed
  rw [kernel_symm f i j,kernel_symm f (i+1) j,kernel_symm f i (j+1),
    kernel_symm f (i+1) (j+1)]
  ring

theorem mixed_diag (f : ℕ → ℝ) (i : ℕ) :
    mixed (kernel f) i i = 2*drop f 0 := by
  simp only [mixed,kernel,drop,gap,Nat.sub_self,Nat.add_sub_cancel_left,
    Nat.sub_eq_zero_of_le (Nat.le_succ i),zero_add,add_zero]
  ring

theorem mixed_strict (f : ℕ → ℝ) (h : i < j) :
    mixed (kernel f) i j = drop f (j-i-1+1) - drop f (j-i-1) := by
  unfold mixed kernel drop
  rw [show gap i j = j-i-1+1 by unfold gap; omega,
      show gap (i+1) j = j-i-1 by unfold gap; omega,
      show gap i (j+1) = j-i-1+1+1 by unfold gap; omega,
      show gap (i+1) (j+1) = j-i-1+1 by unfold gap; omega]
  ring

theorem turn_mirror (hd : ∀ a < N, drop f (N-1-a) = drop f a) (hi : i < N-1) :
    turn f (N-1-1-i) = turn f i := by
  unfold turn
  rw [show N-1-1-i+1 = N-1-i by omega,hd i (by omega),
    show N-1-1-i = N-1-(i+1) by omega,hd (i+1) (by omega),abs_sub_comm]

theorem row_full (hd : ∀ a < N, drop f (N-1-a) = drop f a) (hi : i < N) :
    ∑ j ∈ range N, off (mixed (kernel f)) i j = ∑ r ∈ range (N-1), turn f r := by
  let A := mixed (kernel f)
  have left : ∑ j ∈ range i, off A i j = ∑ j ∈ range i, turn f j := by
    rw [←sum_range_reflect (turn f) i]
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    unfold A
    rw [off,ite_eq_right h.ne',mixed_symm f,mixed_strict f h]
    rw [show i-j-1=i-1-j by omega]
    rfl
  have right : ∑ j ∈ range (N-(i+1)), off A i (i+1+j) =
      ∑ j ∈ range (N-(i+1)), turn f (i+j) := by
    rw [←sum_range_reflect (fun j => turn f (i+j)) (N-(i+1))]
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    unfold A
    rw [off,ite_eq_right (show i ≠ i+1+j by omega),
      mixed_strict f (show i < i+1+j by omega),show i+1+j-i-1=j by omega,
      show i+(N-(i+1)-1-j)=N-1-1-j by omega,turn_mirror hd (by omega)]
    rfl
  change (∑ j ∈ range N, off A i j) = _
  conv_lhs => rw [show N=i+1+(N-(i+1)) by omega,sum_range_add,sum_range_succ,
    left,show off A i i=0 from ite_eq_left rfl,add_zero,right]
  rw [←sum_range_add,show i+(N-(i+1))=N-1 by omega]

theorem row_bound (hd : ∀ a < N, drop f (N-1-a) = drop f a) (hn : n ≤ N) (hi : i < n) :
    ∑ j ∈ range n, off (mixed (kernel f)) i j ≤ ∑ r ∈ range (N-1), turn f r := by
  rw [←row_full hd (lt_of_lt_of_le hi hn)]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hn)
  intro j _ _
  unfold off
  split
  · exact le_rfl
  exact abs_nonneg _

end
end OptimalShift

#print axioms OptimalShift.kernel_symm
#print axioms OptimalShift.mixed_symm
#print axioms OptimalShift.mixed_diag
#print axioms OptimalShift.mixed_strict
#print axioms OptimalShift.turn_mirror
#print axioms OptimalShift.row_full
#print axioms OptimalShift.row_bound
