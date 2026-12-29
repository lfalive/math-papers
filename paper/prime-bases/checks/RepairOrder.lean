import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RecurrentBasis.Repair

open Filter Real

def Rate (X f : ℕ → ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (f n : ℝ) ≤ C * (X n : ℝ)^a

namespace Rate

variable {X f g : ℕ → ℕ} {a b : ℝ}

lemma mul (hf : Rate X f a) (hg : Rate X g b) (hx : Tendsto X atTop atTop) :
    Rate X (fun n => f n*g n) (a+b) := by
  obtain ⟨C,hc,hf⟩ := hf
  obtain ⟨D,hd,hg⟩ := hg
  refine ⟨C*D,mul_pos hc hd,?_⟩
  filter_upwards [hf,hg,hx.eventually (eventually_ge_atTop 1)] with n hu hv hn
  have hp : 0 < (X n : ℝ) := by exact_mod_cast (show 0 < X n by omega)
  rw [Nat.cast_mul,Real.rpow_add hp]
  exact (mul_le_mul hu hv (by positivity) (by positivity)).trans_eq (by ring)

lemma add (hf : Rate X f a) (hg : Rate X g a) :
    Rate X (fun n => f n+g n) a := by
  obtain ⟨C,hc,hf⟩ := hf
  obtain ⟨D,hd,hg⟩ := hg
  refine ⟨C+D,add_pos hc hd,?_⟩
  filter_upwards [hf,hg] with n hu hv
  rw [Nat.cast_add,add_mul]
  exact add_le_add hu hv

lemma lift (hf : Rate X f a) (hab : a ≤ b) (hx : Tendsto X atTop atTop) :
    Rate X f b := by
  obtain ⟨C,hc,hf⟩ := hf
  refine ⟨C,hc,?_⟩
  filter_upwards [hf,hx.eventually (eventually_ge_atTop 1)] with n hu hn
  exact hu.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab) hc.le)

lemma const (X : ℕ → ℕ) (c : ℕ) : Rate X (fun _ => c) 0 := by
  refine ⟨(c : ℝ)+1,by positivity,?_⟩
  filter_upwards with n
  rw [Real.rpow_zero,mul_one]
  linarith

lemma scale (hf : Rate X f a) (c : ℕ) (hx : Tendsto X atTop atTop) :
    Rate X (fun n => c*f n) a := by
  simpa only [zero_add] using (const X c).mul hf hx

lemma self (X : ℕ → ℕ) : Rate X X 1 := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards with n
  rw [Real.rpow_one,one_mul]

lemma comp (hf : Rate id f a) (hg : Rate X g b) (ha : 0 ≤ a) (hu : Tendsto g atTop atTop) :
    Rate X (fun n => f (g n)) (b*a) := by
  obtain ⟨C,hc,hf⟩ := hf
  obtain ⟨D,hd,hg⟩ := hg
  refine ⟨C*D^a,by positivity,?_⟩
  filter_upwards [hu.eventually hf,hg] with n h1 h2
  have h3 := Real.rpow_le_rpow (Nat.cast_nonneg _) h2 ha
  rw [Real.mul_rpow hd.le (by positivity),← Real.rpow_mul (Nat.cast_nonneg _)] at h3
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 hc.le)

lemma log (ha : 0 < a) : Rate id (fun n => Nat.log 2 n) a := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 2)⁻¹,by positivity,?_⟩
  have h := (isLittleO_log_rpow_atTop ha).bound one_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with n hu hn
  have h1 : (2:ℝ)^(Nat.log 2 n) ≤ n :=
    by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hl
  have hp : (0:ℝ) ≤ n := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp a),one_mul] at hu
  rw [inv_mul_eq_div,le_div_iff₀ h2]
  exact hl.trans ((Real.le_norm_self _).trans hu)

lemma beats (hf : Rate X f a) (ha : a < 1) (hx : Tendsto X atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, (f n : ℝ) * (Real.log (X n))^2 < c * (X n : ℝ) := by
  obtain ⟨C,hC,hf⟩ := hf
  have hl := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr ha)).bound
    (show 0 < c/(2*C) by positivity)
  filter_upwards [hf,hx.eventually (tendsto_natCast_atTop_atTop.eventually hl),
    hx.eventually (eventually_ge_atTop 1)] with n h1 h2 hn
  have hp : 0 < (X n : ℝ) := by exact_mod_cast (show 0 < X n by omega)
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at h2
  calc
    _ ≤ C * (X n : ℝ)^a * (c/(2*C)*(X n : ℝ)^(1-a)) :=
      mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    _ = (c/2)*((X n : ℝ)^a * (X n : ℝ)^(1-a)) := by field_simp
    _ = c/2 * (X n : ℝ) := by rw [← Real.rpow_add hp,add_sub_cancel,Real.rpow_one]
    _ < _ := mul_lt_mul_of_pos_right (by linarith) hp

end Rate

end RecurrentBasis.Repair
