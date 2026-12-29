import RepairRare
import Mathlib.NumberTheory.LSeries.WeakPNT

namespace RecurrentBasis.Repair

open Filter Chebyshev Finset
open scoped Classical

lemma seat_sum {j : ℕ} (hj : 2 ≤ dyadic j) (hg : 2 ≤ Real.log (dyadic j)) :
    theta (3/2*(dyadic j:ℝ)) - theta (dyadic j) ≤
      ((seats primes j).card : ℝ) * (Real.log (dyadic j))^2 := by
  let N := dyadic j
  let m := ⌊(3:ℝ)/2*(N:ℝ)⌋₊
  let S := m.primesLE \ N.primesLE
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hj
  have hl : N ≤ m := Nat.le_floor (by linarith)
  have hle : N.primesLE ⊆ m.primesLE := Nat.primesLE_mono hl
  have hu : 2*m ≤ 3*N := by
    have h : (m:ℝ) ≤ 3/2*(N:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show 2*(m:ℝ) ≤ 3*(N:ℝ) by linarith)
  have hS : S ⊆ seats primes j := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hpr⟩ := Nat.mem_primesLE.mp ha
    have hpN : N < p := lt_of_not_ge (fun h => hb (Nat.mem_primesLE.mpr ⟨h,hpr⟩))
    have hN : 2 ≤ N := hj
    change p ∈ (range (2*N+1)).filter (fun z => z ∈ primes ∧ N ≤ z ∧ 2*z ≤ 3*N)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      ⟨hpr,hpr.odd_of_ne_two (by omega)⟩,hpN.le,by omega⟩
  have hh : theta (3/2*(N:ℝ)) - theta N = ∑ p ∈ S, Real.log p := by
    rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE_log,sub_eq_iff_eq_add]
    exact (sum_sdiff hle).symm
  rw [hh]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card hS)) (sq_nonneg _))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  obtain ⟨hp',hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  have hh' : 2*(p:ℝ) ≤ 3*(N:ℝ) := by exact_mod_cast (show 2*p ≤ 3*N by omega)
  have hb : (p:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  have hlog := Real.log_le_log (by exact_mod_cast hpr.pos) hb
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  change 2 ≤ Real.log N at hg
  change Real.log p ≤ (Real.log N)^2
  nlinarith

theorem prime_supply : Large primes := by
  have hx : Tendsto (fun j => (dyadic j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp dyadic_limit
  have hy := hx.const_mul_atTop (show (0:ℝ) < 3/2 by norm_num)
  have hl := tendsto_theta_div_atTop.eventually_const_lt (show (9:ℝ)/10 < 1 by norm_num)
  have hu := tendsto_theta_div_atTop.eventually_lt_const (show (1:ℝ) < 11/10 by norm_num)
  refine ⟨1/4,by norm_num,?_⟩
  filter_upwards [dyadic_limit.eventually_ge_atTop 2,hy.eventually hl,hx.eventually hu,
    (Real.tendsto_log_atTop.comp hx).eventually_ge_atTop 2] with j hj h1 h2 hg
  have hN : 2 ≤ (dyadic j:ℝ) := by exact_mod_cast hj
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have hh : (dyadic j:ℝ)=(2:ℝ)^j := by simp [dyadic]
  rw [← hh]
  apply le_trans _ (seat_sum hj hg)
  linarith

theorem prime_joint {c u s : ℝ} (hc : 0 < c) (ht : 0 < u) (hl : 2*u < s)
    (hf : Few primes c u) (hp : ∀ᶠ n in atTop, n ∈ weak primes c → Pair primes s n)
    (P : ℕ) :
    ∃ B ⊆ primes, (∀ x ∈ primes, x ≤ P → x ∈ B) ∧
      (∀ n, Even n → (Sum primes n ↔ Sum B n)) ∧
      (∃ M : ℕ, ∀ n ≥ M, Even n → Sum B n) ∧ Joint B :=
  thin_of_few prime_supply hc ht hl hf hp P

#print axioms prime_supply
#print axioms prime_joint

end RecurrentBasis.Repair
