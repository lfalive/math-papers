import BlockCore
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

omit [RulerLists family] in
lemma amount (A : Finset (Finset ι)) (w : Finset ι → ℕ) (i : ι) :
    (∑ U ∈ A, w U • once U) i = ∑ U ∈ A.filter (fun U => i ∈ U), w U := by
  rw [sum_filter]
  simp [once_at]

variable [Fintype ι]

theorem fee_cap (r : ℕ) (ρ : ι → ℕ) (k : ℕ) (hk : 1 ≤ k) (i : ι)
    (w : Finset ι → ℕ) (m : ℕ) (hm : ∀ U ∈ active r ρ k, i ∈ U → w U ≤ m) :
    (∑ U ∈ active r ρ k, w U • once U) i ≤
      ((Fintype.card ι-1).choose (k-1))*m := by
  rw [amount]
  let A := (active r ρ k).filter fun U => i ∈ U
  let D := (powersetCard k (univ : Finset ι)).filter fun U => ({i} : Finset ι) ⊆ U
  have hd : A ⊆ D := by
    intro U hU
    obtain ⟨hu,hi⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1,singleton_subset_iff.mpr hi⟩
  have he : D.card=(Fintype.card ι-1).choose (k-1) := by
    unfold D
    rw [card_filter_powersetCard_subset {i} univ k (subset_univ _) (by simpa using hk)]
    simp
  have h1 : ∑ U ∈ A, w U ≤ ∑ _U ∈ A, m := by
    apply sum_le_sum
    intro U hU
    exact hm _ (mem_filter.mp hU).1 (mem_filter.mp hU).2
  rw [sum_const,smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right m ((card_le_card hd).trans_eq he))

omit [Fintype ι] in
lemma old_by_touch {r : ℕ} {ρ : ι → ℕ} {U : Finset ι} {i : ι}
    (T : Finset ℕ) (hi : i ∈ U) : localOld r ρ T U ⊆ touch r T (ρ i) := by
  intro j hj
  obtain ⟨ht,n,hn,hj,h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨ht,n,hn,h i hi,hj⟩

#print axioms amount
#print axioms fee_cap
end
end JointGrid.Multi
