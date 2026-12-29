import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

namespace PrimeRows
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def coeff (m q : ℕ) := ∑ z ∈ primitiveRoots m ℂ, z^q

variable {m q : ℕ}

theorem roots_sum (hm : 0 < m) (q : ℕ) :
    (∑ z ∈ nthRootsFinset m (1:ℂ), z ^ q) = if m ∣ q then (m:ℂ) else 0 := by
  let t := Complex.exp (2 * Real.pi * Complex.I / m)
  have ht : IsPrimitiveRoot t m := Complex.isPrimitiveRoot_exp _ hm.ne'
  have hn : t ≠ 0 := ht.ne_zero hm.ne'
  split
  · next h =>
      obtain ⟨k,rfl⟩ := h
      rw [sum_congr rfl (g:=fun _ => (1:ℂ)) (fun z hz => by
        rw [pow_mul,(mem_nthRootsFinset hm _).mp hz,one_pow])]
      simp [ht.card_nthRootsFinset]
  next h =>
    have he : (∑ z ∈ nthRootsFinset m (1:ℂ), z^q) * t^q =
        ∑ z ∈ nthRootsFinset m (1:ℂ), z^q := by
      rw [sum_mul]
      apply sum_bij (fun z _ => z*t)
      · intro z hz
        rw [mem_nthRootsFinset hm, mul_pow, (mem_nthRootsFinset hm _).mp hz, ht.pow_eq_one, one_mul]
      · exact fun _ _ _ _ e => mul_right_cancel₀ hn e
      · intro z hz
        refine ⟨z/t,?_,div_mul_cancel₀ z hn⟩
        rw [mem_nthRootsFinset hm,div_pow,(mem_nthRootsFinset hm _).mp hz,ht.pow_eq_one,div_one]
      · exact fun z _ => (mul_pow z t q).symm
    by_contra hzero
    exact h ((ht.pow_eq_one_iff_dvd q).mp (mul_left_cancel₀ hzero (he.trans (mul_one _).symm)))

theorem ramanujan (hm : 0 < m) (q : ℕ) :
    coeff m q = ∑ l ∈ m.divisors, (μ (m/l) : ℂ) * (if l ∣ q then (l:ℂ) else 0) := by
  have he (n : ℕ) (hn : 0 < n) :
      ∑ l ∈ n.divisors, coeff l q = if n ∣ q then (n:ℂ) else 0 := by
    have hd : (n.divisors : Set ℕ).PairwiseDisjoint fun l => primitiveRoots l ℂ :=
      fun _ _ _ _ hne => IsPrimitiveRoot.disjoint hne
    unfold coeff
    rw [← sum_biUnion hd,← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    exact roots_sum hn q
  have h := sum_eq_iff_sum_mul_moebius_eq.mp he m hm
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℂ) * (if b ∣ q then (b:ℂ) else 0))] at h
  exact h.symm

theorem prime_coeff (hm : 0 < m) (hq : q.Prime) :
    coeff m q = (μ m : ℂ) + if q ∣ m then (μ (m/q) : ℂ)*q else 0 := by
  rw [ramanujan hm]
  have he (l : ℕ) : (μ (m/l) : ℂ) * (if l ∣ q then (l:ℂ) else 0) =
      (if l = 1 then (μ m : ℂ) else 0) + (if l = q then (μ (m/q) : ℂ)*q else 0) := by
    by_cases h : l=1
    · simp [h,hq.ne_one.symm]
    by_cases hh : l=q
    · simp [hh,hq.ne_one]
    simp [Nat.dvd_prime hq,h,hh]
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp [Nat.mem_divisors,hm.ne']

#print axioms ramanujan
#print axioms prime_coeff
end PrimeRows
