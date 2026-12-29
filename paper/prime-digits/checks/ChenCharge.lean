import Mathlib

/-! A pointwise and an averaged Chen switching inequality.
The set I indexes already sifted squarefree rows. The marked factors are those
in [N^a,N^b). All variables are integers up to the final analytic interface. -/

namespace CentralChen

def charge (k r : ℕ) : ℕ :=
  if 3 ≤ k then if r = 0 then 2 else if r = 1 then 1 else 0 else 0

theorem row (k r : ℕ) :
    2 ≤ (if k ≤ 2 then 2 else 0) + r + charge k r := by
  unfold charge
  split_ifs <;> omega

variable {ι : Type*}

private theorem cardIf (I : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (I.filter P).card = ∑ i ∈ I, if P i then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem exactCharge (I : Finset ι) (k r : ι → ℕ) :
    ∑ i ∈ I, charge (k i) (r i) =
      2 * (I.filter fun i => 3 ≤ k i ∧ r i = 0).card +
      (I.filter fun i => 3 ≤ k i ∧ r i = 1).card := by
  classical
  simp only [cardIf, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold charge
  split_ifs <;> omega

theorem bound (I : Finset ι) (k r : ι → ℕ) :
    2 * I.card ≤ 2 * (I.filter fun i => k i ≤ 2).card + (∑ i ∈ I, r i) +
      (2 * (I.filter fun i => 3 ≤ k i ∧ r i = 0).card +
      (I.filter fun i => 3 ≤ k i ∧ r i = 1).card) := by
  rw [← exactCharge]
  have h := Finset.sum_le_sum (s := I) (fun i _ => row (k i) (r i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simpa [← Finset.sum_filter, mul_comm] using h

theorem doubleCount {ρ : Type*} (I : Finset ι) (R : Finset ρ)
    (P : ι → ρ → Prop) [∀ i j, Decidable (P i j)] :
    ∑ i ∈ I, (R.filter (P i)).card =
      ∑ j ∈ R, (I.filter fun i => P i j).card := by
  simp only [cardIf]
  exact Finset.sum_comm

end CentralChen

#print axioms CentralChen.bound
#print axioms CentralChen.doubleCount
