import Intervals

/-! Eliminating the second shore of the residual inequality. -/
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1500000

def hits (A : Mat V) (S : Finset V) (j : V) : ℕ := ∑ i ∈ S, tick (A i j)

def excess (A : Mat V) (p : V → ℕ) (S : Finset V) : ℕ :=
  ∑ j ∈ Sᶜ, (hits A S j - p j)

theorem worst_shore (A : Mat V) (q p : V → ℕ) (S : Finset V) :
    (∀ T : Finset V, Disjoint S T →
      area A S T ≤ (∑ i ∈ S, q i) + ∑ j ∈ T, p j) ↔
    excess A p S ≤ ∑ i ∈ S, q i := by
  have ea (T : Finset V) : area A S T = ∑ j ∈ T, hits A S j := by
    unfold area hits
    exact sum_comm
  let v := fun j => hits A S j - p j
  constructor
  · intro h
    let T := Sᶜ.filter (fun j => p j < hits A S j)
    have hd : Disjoint S T := by
      exact disjoint_left.mpr fun _ hi ht => (mem_compl.mp (mem_filter.mp ht).1) hi
    have hx : (∑ j ∈ T, v j) = excess A p S := by
      refine sum_subset (filter_subset _ _) ?_
      intro j hj hn
      have he : ¬p j < hits A S j := fun he => hn (mem_filter.mpr ⟨hj,he⟩)
      exact Nat.sub_eq_zero_of_le (le_of_not_gt he)
    have hy : (∑ j ∈ T, v j) + ∑ j ∈ T, p j = area A S T := by
      rw [ea,←sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      exact Nat.sub_add_cancel (le_of_lt (mem_filter.mp hj).2)
    have hz := h T hd
    rw [←hx]
    omega
  intro h T hd
  have ht : T ⊆ Sᶜ := fun _ ht => mem_compl.mpr fun hs => disjoint_left.mp hd hs ht
  calc
    area A S T = ∑ j ∈ T, hits A S j := ea T
    _ ≤ ∑ j ∈ T, (v j + p j) := by
      refine sum_le_sum fun j _ => ?_
      unfold v
      omega
    _ = (∑ j ∈ T, v j) + ∑ j ∈ T, p j := sum_add_distrib
    _ ≤ (∑ i ∈ S, q i) + ∑ j ∈ T, p j :=
      Nat.add_le_add_right ((sum_le_sum_of_subset ht).trans h) _

open SimpleGraph
variable {G : SimpleGraph V} {r b : V → ℕ}

theorem single_side : CrossBound G r b ↔
    ∀ S : Finset V, excess (flex G r b) (freeQuota G r b) S ≤
      ∑ i ∈ S, freeQuota G b r i := by
  exact forall_congr' fun S => worst_shore _ _ _ S

theorem oneTest [DecidableRel G.Adj] :
    Painted G r b ↔ goodTotals G r b ∧ sep G r b ∧
      (∀ i, row (tie G b) i ≤ r i) ∧ (∀ i, row (tie G r) i ≤ b i) ∧
      ∀ S : Finset V, excess (flex G r b) (freeQuota G r b) S ≤
        ∑ i ∈ S, freeQuota G b r i := by
  rw [scoreTest,Criterion,single_side]

#print axioms worst_shore
#print axioms oneTest
end
end FixedTotals
