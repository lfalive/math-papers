import KScale
import Mathlib.Tactic.FieldSimp

namespace Kimberling
open MeasureTheory intervalIntegral

noncomputable section
variable (S : System)

def cell (z : ℂ) (N d k : ℕ) :=
  weight z (Real.log ((d : ℝ) * k / N))

def moment (z : ℂ) (N d : ℕ) :=
  ∑ k ∈ Finset.Ico (N/d) N, (F S k : ℂ) * (cell z N d k - cell z N d (k+1))

theorem cell_integral {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : 0 < k) :
    z * (∫ t in (Real.log k)..(Real.log (↑(k+1 : ℕ))), (profile S t : ℂ) * weight z t) =
    (F S k : ℂ) * (weight z (Real.log k) - weight z (Real.log (↑(k+1 : ℕ)))) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (∫ t in Real.log k..Real.log (↑(k+1 : ℕ)), (profile S t : ℂ) * weight z t) =
      ∫ t in Real.log k..Real.log (↑(k+1 : ℕ)), (F S k : ℂ) * weight z t := by
    apply intervalIntegral.integral_congr_Ioo_of_le (Real.log_le_log hp (by exact_mod_cast k.le_succ))
    intro t ht
    have h1 := Real.exp_lt_exp.mpr ht.1
    have h2 := Real.exp_lt_exp.mpr ht.2
    rw [Real.exp_log hp] at h1
    rw [Real.exp_log (by positivity),Nat.cast_add,Nat.cast_one] at h2
    dsimp only [profile]
    rw [Nat.floor_eq_iff (Real.exp_pos t).le |>.mpr ⟨h1.le,h2⟩]
  rw [h,intervalIntegral.integral_const_mul]
  unfold weight
  rw [integral_exp_mul_complex (neg_ne_zero.mpr hz)]
  field_simp
  ring

private theorem cell_eq (z : ℂ) {N d k : ℕ} (hN : 0 < N) (hd : 0 < d) (hk : 0 < k) :
    cell z N d k = weight z (-Real.log N) * weight z (Real.log d) * weight z (Real.log k) := by
  rw [cell,← weight_add,← weight_add,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  congr 1
  ring

theorem moment_eq {z : ℂ} (hz : z ≠ 0) {N d : ℕ} (hN : 0 < N)
    (hd : 0 < d) (hdiv : d ∣ N) :
    moment S z N d = z * weight z (-Real.log N) *
      edge (profile S) z (Real.log d) (Real.log N) := by
  have hl : Real.log (↑(N/d : ℕ)) = Real.log N - Real.log d := by
    rw [Nat.cast_div hdiv (by positivity), Real.log_div (by positivity) (by positivity)]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun n : ℕ => Real.log n)
    (Nat.div_le_self N d)
    (fun _ _ => weighted_integrable (profile S) z _ _ (profile_integrable S _ _))
  rw [hl] at hsum
  unfold edge moment
  rw [← hsum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 0 < k := (Nat.div_pos (Nat.le_of_dvd hN hdiv) hd).trans_le (Finset.mem_Ico.mp hk).1
  rw [cell_eq z hN hd hk',cell_eq z hN hd (Nat.succ_pos k)]
  linear_combination -(weight z (-Real.log N) * weight z (Real.log d)) * cell_integral S hz hk'

def total (z : ℂ) (N : ℕ) := moment S z N 2 + moment S z N 3

theorem total_abs {z : ℂ} (hz : z ≠ 0) {N : ℕ} (hN : 0 < N)
    (h2 : 2 ∣ N) (h3 : 3 ∣ N) :
    Real.exp (-z.re * Real.log N) * ‖total S z N‖ =
      ‖z‖ * ‖boundary (profile S) z (Real.log 2) (Real.log 3) (Real.log N)‖ := by
  rw [total,moment_eq S hz hN (by norm_num) h2,moment_eq S hz hN (by norm_num) h3,
    ← mul_add, norm_mul,norm_mul,weight_norm]
  unfold boundary
  have h : Real.exp (-z.re * Real.log N) * Real.exp (-z.re * -Real.log N) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  linear_combination ‖z‖ * ‖edge (profile S) z (Real.log 2) (Real.log N) +
      edge (profile S) z (Real.log 3) (Real.log N)‖ * h

def FiniteWitness (z : ℂ) : Prop :=
  78788279/100000000 < z.re ∧ z.re < 787883/1000000 ∧ ‖z‖ ≤ 1628 ∧
    weight z (Real.log 2) + weight z (Real.log 3) = -1 ∧
    24999 < ‖total S z 960000‖

theorem witness_of_finite {z : ℂ} (h : FiniteWitness S z) : Witness S z := by
  obtain ⟨hl,_,hn,hroot,hw⟩ := h
  have hz : z ≠ 0 := by intro e; rw [e,Complex.zero_re] at hl;norm_num at hl
  have e := total_abs S hz (show 0 < 960000 by norm_num) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at e
  refine ⟨by linarith,hroot,?_⟩
  have h0 := Real.exp_pos (-z.re * Real.log 960000)
  have ht := mul_lt_mul_of_pos_left hw h0
  rw [e] at ht
  have hb := norm_nonneg (boundary (profile S) z (Real.log 2) (Real.log 3) (Real.log 960000))
  linarith [mul_le_mul_of_nonneg_right hn hb,mul_le_mul_of_nonneg_right hl.le hb]

#print axioms Kimberling.moment_eq
#print axioms Kimberling.witness_of_finite

end
end Kimberling
