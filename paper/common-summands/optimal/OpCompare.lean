import OpResponse

/-! Finite comparison of the observed loads with the loads in a smooth model. -/
namespace OptimalShift
open Finset
noncomputable section

def Prob (n : ℕ) (w : ℕ → ℝ) := (∀ i ≤ n, 0 ≤ w i) ∧ cdf w n = 1
def mix (n : ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ → ℝ) (i : ℕ) :=
  ∑ a ∈ range (n+1), w a * X a i
def dot (m : ℕ) (x y : ℕ → ℝ) := ∑ i ∈ range (m+1), x i*y i
def gram (m : ℕ) (X Y : ℕ → ℕ → ℝ) (a b : ℕ) := dot m (X a) (Y b)
def value (n m : ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ → ℝ) := dot m (mix n w X) (mix n w X)
def var (m : ℕ) (v : ℕ → ℝ) := |v m| + ∑ i ∈ range m, |v i-v (i+1)|

variable {n m : ℕ} {w x y : ℕ → ℝ} {A B : ℕ → ℕ → ℝ} {D V : ℝ}

theorem abel_bound (hd : ∀ i ≤ m, |cdf x i| ≤ D) (hv : var m y ≤ V) :
    |dot m x y| ≤ D*V := by
  have hn : 0 ≤ D := (abs_nonneg _).trans (hd m le_rfl)
  have eq : dot m x y = cdf x m*y m + ∑ i ∈ range m, cdf x i * (y i - y (i+1)) := by
    rw [dot,abel_sum]
    simp only [bias, sub_mul]
    rw [sum_sub_distrib,←mul_sum,sum_range_sub']
    ring
  rw [eq]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv hn))
  rw [abs_mul,var,mul_add,mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_right (hd m le_rfl) (abs_nonneg _))
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hd i (mem_range.mp hi).le) (abs_nonneg _)

theorem prob_sum (hw : Prob n w) {f : ℕ → ℝ} {e : ℝ} (h : ∀ i ≤ n, f i ≤ e) :
    ∑ i ∈ range (n+1), w i*f i ≤ e := by
  refine le_trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (h i (Nat.le_of_lt_succ (mem_range.mp hi))) (hw.1 i (Nat.le_of_lt_succ (mem_range.mp hi))))) ?_
  rw [←sum_mul,←cdf,hw.2,one_mul]

theorem quad_bound (hw : Prob n w) {e : ℝ} (hh : ∀ i ≤ n, ∀ j ≤ n, |A i j| ≤ e) :
    |quad n w A| ≤ e := by
  unfold quad
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b := ∑ i ∈ range (n+1), w i * |∑ j ∈ range (n+1), w j * A i j|) ?_ ?_
  · exact le_of_eq (sum_congr rfl fun i hi => by
      rw [abs_mul,abs_of_nonneg (hw.1 i (Nat.le_of_lt_succ (mem_range.mp hi)))])
  refine prob_sum hw fun i hi => (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (prob_sum hw (hh i hi))
  exact le_of_eq (sum_congr rfl fun j hj => by
    rw [abs_mul,abs_of_nonneg (hw.1 j (Nat.le_of_lt_succ (mem_range.mp hj)))])

theorem dot_mix (n m : ℕ) (w : ℕ → ℝ) (A B : ℕ → ℕ → ℝ) :
    dot m (mix n w A) (mix n w B) = quad n w (gram m A B) := by
  unfold dot mix quad gram
  simp only [dot,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  ring

theorem compare (hw : Prob n w)
    (hd : ∀ a ≤ n, ∀ i ≤ m, |cdf (fun j => A a j - B a j) i| ≤ D)
    (hv : ∀ a ≤ n, var m (B a) ≤ V) :
    |value n m w A - value n m w B - value n m w (fun a i => A a i - B a i)| ≤ 2*D*V := by
  let E a i := A a i - B a i
  have h := quad_bound hw (A := gram m E B)
    (fun i hi j hj => abel_bound (hd i hi) (hv j hj))
  rw [←dot_mix] at h
  have he (i) : mix n w E i = mix n w A i - mix n w B i := by
    simp only [mix,E,mul_sub,sum_sub_distrib]
  have eq : value n m w A - value n m w B - value n m w E =
      2 * dot m (mix n w E) (mix n w B) := by
    unfold value dot
    rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [he]
    ring
  change |value n m w A - value n m w B - value n m w E| ≤ _
  rw [eq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end
end OptimalShift

#print axioms OptimalShift.abel_bound
#print axioms OptimalShift.prob_sum
#print axioms OptimalShift.quad_bound
#print axioms OptimalShift.dot_mix
#print axioms OptimalShift.compare
