import BinaryVisit
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace VisitWalk
open Filter Topology

/-- The n-th return time, including the initial visit for n=0. -/
def a (n : ℕ) := (time n).getD 0

theorem a_eq (n : ℕ) : time n = some (a n) := by
  obtain ⟨t,ht⟩ := time_exists n
  simp [a,ht]

theorem a_upper (n : ℕ) : a n ≤ n*(n+1) :=
  upper (index_time.mp (a_eq n)).2.le

theorem real_lower {n : ℕ} (hn : 0 < n) :
    (n:ℝ)^2 - n*Real.logb 2 n < a n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (n:ℝ)*(n+1) ≤ a n + (n:ℝ)*(Nat.clog 2 n:ℝ) := by
    exact_mod_cast binary_bound hn (a_eq n)
  rw [← Real.natCeil_logb_natCast] at hb
  push_cast at hb
  have hl := Nat.ceil_lt_add_one (Real.logb_nonneg (b:=2) (by norm_num) h)
  nlinarith [mul_lt_mul_of_pos_left hl (show (0:ℝ)<n by linarith)]

theorem asymptotic : Tendsto (fun n : ℕ => (a n:ℝ) / (n:ℝ)^2) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 1 - Real.logb 2 n / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hlog
  have hu : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (n:ℝ)^2 - n*Real.logb 2 n := by field_simp
      _ ≤ _ := (real_lower hn).le
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (n:ℝ)*(n+1) := by exact_mod_cast a_upper n
      _ = _ := by field_simp

#print axioms real_lower
#print axioms asymptotic

end VisitWalk
