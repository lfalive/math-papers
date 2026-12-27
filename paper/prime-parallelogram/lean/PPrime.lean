import PBounds
import Mathlib.NumberTheory.Chebyshev

namespace PrimeLaw.Sift

open Finset

lemma pool_one (x : ℕ) : (pool x 1 0).card = x.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext n
  simp [mem_pool,Nat.mem_primesLE,Nat.modEq_zero_iff_dvd]

lemma dyadic_pi {x k : ℕ} (hx : 4 ≤ x) (hk : 0 < k) (hu : x ≤ 2^k) :
    (x:ℝ) / k ≤ x.primeCounting := by
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ) < x)
  have hp : (0:ℝ) < x := by linarith [(show (4:ℝ) ≤ x by exact_mod_cast hx)]
  have hl := Real.log_le_log hp (show (x:ℝ) ≤ (2:ℝ)^k by exact_mod_cast hu)
  rw [Real.log_pow] at hl
  refine le_trans ?_ (Chebyshev.pi_ge_of_four_le hx)
  rw [div_le_div_iff₀ (by positivity) hlog]
  exact (mul_le_mul_of_nonneg_left hl hp.le).trans_eq (by ring)

lemma moderate {x : ℕ} (hx : 10000 < x) (hu : x < 64^8) :
    2*((x:ℝ)/128 + Nat.sqrt (2*x)) + 2 < x.primeCounting := by
  have hs : (Nat.sqrt (2*x):ℝ)^2 ≤ 2*(x:ℝ) := by exact_mod_cast Nat.sqrt_le' (2*x)
  have hp : (10000:ℝ) < x := by exact_mod_cast hx
  by_cases h : x ≤ 2^20
  · refine lt_of_lt_of_le ?_ (dyadic_pi (by omega) (by decide) h)
    have ht : (Nat.sqrt (2*x):ℝ) ≤ 3*(x:ℝ)/200 := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (Nat.cast_nonneg (α:=ℝ) x)]
    norm_num
    linarith
  · have h₁ : x ≤ 2^48 := by omega
    have h₂ : (1048576:ℝ) < x := by exact_mod_cast (show 1048576 < x by omega)
    refine lt_of_lt_of_le ?_ (dyadic_pi (by omega) (by decide) h₁)
    have ht : (Nat.sqrt (2*x):ℝ) ≤ (x:ℝ)/600 := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂.le) (Nat.cast_nonneg (α:=ℝ) x)]
    norm_num
    linarith

lemma prime_choice (x : ℕ) (hx : 10000 < x) :
    ∃ y ∈ pool x 1 0, y ∉ ({2,x} : Finset ℕ) ∧ Avoid x 1 y x := by
  have hf : ({2,x} : Finset ℕ).card = 2 := by simp [show 2 ≠ x by omega]
  by_cases h : x < 64^8
  · refine choose_outside x _ (crude x 1 0) ?_
    rw [hf,pool_one]
    exact_mod_cast moderate hx h
  obtain ⟨z,hl,hu⟩ := eighthRoot x
  have hz : 64 ≤ z := by
    by_contra! hab
    have := Nat.pow_le_pow_left (show z+1 ≤ 64 by omega) 8
    omega
  refine large_avoid (by decide) (by omega) (by simpa using hz) hl hu (by norm_num)
    (control_one (by omega) (by omega) hu) x _
    (by rw [hf]; exact (by decide : 2 ≤ 64^6).trans (Nat.pow_le_pow_left hz 6)) ?_
  rw [pool_one, Nat.cast_one,div_one]
  refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge_of_four_le (by omega))
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ) < x)
  apply (div_lt_div_iff_of_pos_right hlog).mpr
  rw [mul_comm _ (x:ℝ)]
  exact mul_lt_mul_of_pos_left (by linarith [Real.log_two_gt_d9])
    (by exact_mod_cast (show 0 < x by omega))

theorem prime_step : PrimeStep := by
  intro p _ hp
  obtain ⟨q,hq,hne,ha⟩ := prime_choice p hp
  obtain ⟨⟨hle,_⟩,hprime⟩ := mem_pool.mp hq
  have := hprime.two_le
  simp only [mem_insert, mem_singleton, not_or] at hne
  exact ⟨q,hprime,by omega,by omega,prime_avoid ha (by omega)⟩

end PrimeLaw.Sift
