import MCount
import MSharp

open Finset Real Filter PrimePairSieve PrimePairSieve.Critical
open scoped Topology
noncomputable section
namespace Pool

variable {S : Finset ℕ} {K : ℝ}

lemma rate_cell (hs : Good S) (n : ℕ) :
    rate (period S) (cell S n) = model S n := by
  unfold rate weight
  rw [comp_size hs,cell_size hs,phi_exact hs,period,Nat.cast_prod,← prod_inv_distrib,one_div,
    ← prod_inv_distrib,← prod_mul_distrib,← prod_mul_distrib,← prod_div_distrib]
  unfold model tens
  apply prod_congr rfl
  intro r hr
  have hp : 1 < (r:ℝ) := by exact_mod_cast (hs r hr).one_lt
  have hp0 : 0 < (r:ℝ) := by linarith
  have hp1 : 0 < (r:ℝ)-1 := by linarith
  unfold loc
  simp only [← Nat.dvd_iff_mod_eq_zero]
  split <;> field_simp <;> ring

def euler (S : Finset ℕ) (K : ℝ) :=
  (∑ n ∈ evenReps S, exp (-K * model S n))/(period S:ℝ)

lemma profile_eq (hs : Good S) (ht : 2 ∈ S) (K : ℝ) :
    profile (period S) (cells S) K = euler S K := by
  have hd : Set.PairwiseDisjoint (cells S : Set (Finset ℕ)) id :=
    fun U hU V hV hne => cells_disjoint S U hU V hV hne
  unfold profile euler
  rw [← cells_cover hs ht,sum_biUnion hd,sum_div]
  apply sum_congr rfl
  intro T hT
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hT
  have he : (∑ n ∈ cell S a, exp (-K * model S n)) =
      ∑ _ ∈ cell S a, exp (-K * rate (period S) (cell S a)) := by
    apply sum_congr rfl
    intro n hn
    rw [← rate_cell hs n,cell_eq hn]
  rw [id,he,sum_const,nsmul_eq_mul,term,weight]
  ring

/-- A finite Euler average is a lower bound up to any fixed tolerance,
    with a power saving in the proportion of exceptions. -/
theorem finite_euler {P : ℕ → Finset ℕ} {k : ℕ → ℕ} (H : Sequence P k K)
    (hK : 0 < K) (hs : Good S) (ht : 2 ∈ S) {r : ℝ} (hr : r < euler S K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ((rare X (P X) (k X) r).card:ℝ) ≤ (P X).card.choose (k X) * (X:ℝ)^(-c) := by
  exact typical H hK (even_iff_two_dvd.mpr (factor ht)) (cells_shell hs ht)
    (cells_disjoint S) (by rwa [profile_eq hs ht])

end Pool
