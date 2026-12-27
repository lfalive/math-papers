import KBalance
import KGrowth
import Mathlib.Algebra.Order.Floor.Semifield

namespace Kimberling

noncomputable section
open MeasureTheory

variable (S : System)

def profile (x : ℝ) := F S ⌊Real.exp x⌋₊

theorem count_mono : Monotone (count S.b) := by
  intro m n h
  rw [count_le (bStrict S)]
  exact h.trans_lt (firstAfter (bStrict S) n)

theorem profile_integrable (a b : ℝ) :
    IntervalIntegrable (profile S) volume a b := by
  have hm : Monotone (fun x : ℝ => ⌊Real.exp x⌋₊) :=
    fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h)
  have hc : Monotone (fun x : ℝ => 11 * (count S.b ⌊Real.exp x⌋₊ : ℝ)) := by
    intro x y h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast count_mono S (hm h)) (by norm_num)
  have hd : Monotone (fun x : ℝ => 6 * (⌊Real.exp x⌋₊ : ℝ)) := by
    intro x y h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm h) (by norm_num)
  simp only [F_eq,show profile S = fun x => F S ⌊Real.exp x⌋₊ from rfl]
  exact (hc.intervalIntegrable.sub hd.intervalIntegrable).add intervalIntegrable_const

theorem profile_delay (t : ℝ) (ht : 0 ≤ t) :
    |profile S t + profile S (t-Real.log 2) + profile S (t-Real.log 3)| ≤ 9 := by
  have h : 1 ≤ ⌊Real.exp t⌋₊ :=
    Nat.le_floor (by simp [Real.one_le_exp_iff,ht])
  simp only [profile,Real.exp_sub,Real.exp_log (show (0 : ℝ) < 2 by norm_num),
    Real.exp_log (show (0 : ℝ) < 3 by norm_num),Nat.floor_div_ofNat]
  exact delay S _ h

def Witness (z : ℂ) : Prop :=
  Certificate (profile S) z (Real.log 2) (Real.log 3) (Real.log 960000)

theorem scale_signs {z : ℂ} (h : Witness S z) {Y : ℝ} (hY : 2880000 ≤ Y)
    (hr : 9 ≤ (Y/960000)^z.re) :
    (∃ t ∈ Set.Ioc (Y/9) Y, (Y/960000)^z.re ≤ F S ⌊t⌋₊) ∧
    (∃ t ∈ Set.Ioc (Y/9) Y, F S ⌊t⌋₊ ≤ -(Y/960000)^z.re) := by
  have h0 : 0 < Y := by linarith
  have h1 : Real.log 960000 ≤ Real.log Y - Real.log 3 := by
    rw [← Real.log_div h0.ne' (by norm_num)]
    exact Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.exp (z.re*(Real.log Y - Real.log 960000)) = (Y/960000)^z.re := by
    rw [Real.rpow_def_of_pos (by positivity),Real.log_div h0.ne' (by norm_num),mul_comm]
  have ht (t : ℝ) (ht : t ∈ Set.Ioc (Real.log Y - Real.log 3 - Real.log 3) (Real.log Y)) :
      Real.exp t ∈ Set.Ioc (Y/9) Y := by
    have h3 := Real.exp_lt_exp.mpr ht.1
    have h4 := Real.exp_le_exp.mpr ht.2
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log h0,Real.exp_log (by norm_num)] at h3
    rw [Real.exp_log h0] at h4
    exact ⟨by linarith,h4⟩
  have hl : 0 ≤ Real.log 960000 := Real.log_nonneg (by norm_num)
  have h3 := both_signs (profile_integrable S) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3)) h
    (fun t ht => profile_delay S t (hl.trans ht)) (Real.log Y) h1 (h2.symm ▸ hr)
  rw [h2] at h3
  obtain ⟨⟨x,hx,hxx⟩,⟨y,hy,hyy⟩⟩ := h3
  exact ⟨⟨_,ht x hx,hxx⟩,⟨_,ht y hy,hyy⟩⟩

#print axioms Kimberling.profile_delay
#print axioms Kimberling.scale_signs

end
end Kimberling
