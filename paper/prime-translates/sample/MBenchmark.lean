import MMono

open Finset Real Filter PrimePairSieve PrimePairSieve.Critical
open scoped Topology
noncomputable section
namespace Pool

def primes (y : ℕ) := insert 2 ((range y).filter Nat.Prime)
def benchmark (K : ℝ) := ⨆ y : ℕ, euler (primes y) K

variable {S : Finset ℕ} {K r : ℝ}

lemma primes_good (y : ℕ) : Good (primes y) := by
  intro p hp
  rcases mem_insert.mp hp with h|h
  · exact h.symm ▸ Nat.prime_two
  · exact (mem_filter.mp h).2

lemma primes_two (y : ℕ) : 2 ∈ primes y := mem_insert_self _ _

lemma euler_bound (hs : Good S) (hK : 0 < K) : euler S K ≤ 1 := by
  rw [total,div_le_iff₀ (Nat.cast_pos.mpr (positive hs)),one_mul]
  refine le_trans (b := ∑ _n ∈ range (period S), (1:ℝ)) ?_ (by simp)
  apply sum_le_sum
  intro n _
  unfold mass
  split
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (model_nn hs _))
  · norm_num

lemma finite_bound (hK : 0 < K) :
    BddAbove (Set.range fun y : ℕ => euler (primes y) K) := by
  refine ⟨1,?_⟩
  rintro _ ⟨y,rfl⟩
  exact euler_bound (primes_good y) hK

theorem euler_limit (hK : 0 < K) :
    Tendsto (fun y => euler (primes y) K) atTop (𝓝 (benchmark K)) := by
  refine tendsto_atTop_ciSup ?_ (finite_bound hK)
  intro a b h
  apply increasing (primes_good a) (primes_two a) (primes_good b)
  exact Finset.insert_subset_insert 2 (filter_subset_filter Nat.Prime (range_mono h))

theorem initial (hK : 0 < K) : exp (-2*K)/2 ≤ benchmark K := by
  apply le_ciSup_of_le (finite_bound hK) 0
  unfold euler evenReps primes period model tens loc
  have hr : range 2 = {0,1} := by decide
  norm_num [hr, sum_filter]
  exact le_of_eq (by congr 2; ring)

lemma room (hr : r < euler S K) : ∃ t : ℝ, K < t ∧ r < euler S t := by
  have hh : Continuous (euler S) := by unfold euler; fun_prop
  have hm := (hh.continuousWithinAt (s:=Set.Ioi K) (x:=K)).eventually (eventually_gt_nhds hr)
  have hK : ∀ᶠ t in 𝓝[>] K, K < t := self_mem_nhdsWithin
  exact (hK.and hm).exists

/-- Power-saving lower-tail estimate at the limiting Euler benchmark.
    The candidate pool need not have positive relative density among the primes. -/
theorem sampling {P : ℕ → Finset ℕ} {k : ℕ → ℕ}
    (hK : 0 < K)
    (hg : Tendsto (fun x : ℕ => ((P x).card:ℝ)/log x) atTop atTop)
    (hp : ∀ᶠ X in atTop, ∀ p ∈ P X, Nat.Prime p ∧ p ≤ X)
    (hk : Tendsto (fun x : ℕ => (k x:ℝ)/log x) atTop (𝓝 K))
    (hr : r < benchmark K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ((rare X (P X) (k X) r).card:ℝ) ≤ (P X).card.choose (k X) * (X:ℝ)^(-c) := by
  obtain ⟨y,hy⟩ := exists_lt_of_lt_ciSup hr
  obtain ⟨t,ht,h⟩ := room hy
  refine finite_euler ⟨hg,hp,?_⟩ (hK.trans ht) (primes_good y) (primes_two y) h
  filter_upwards [hk.eventually_lt_const ht,eventually_ge_atTop 2] with X hx hx'
  exact ((div_lt_iff₀ (Real.log_pos (by exact_mod_cast hx' : (1:ℝ) < X))).mp hx).le

end Pool
