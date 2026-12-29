import Mathlib

/- A block form of the fourth trace bound for real matrices. Each
   block is allowed a different supporting column interval. -/
namespace SymbolBlocks
open Finset
variable {ι κ β : Type*}

def trace4 (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ k ∈ I, (∑ j ∈ J, A i j * A k j)^2

def energy (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) (x : κ → ℝ) : ℝ :=
  ∑ i ∈ I, (∑ j ∈ J, A i j * x j)^2

theorem pair_sq (J : Finset κ) (x : κ → ℝ) :
    (∑ j ∈ J, x j)^2 = ∑ v ∈ J ×ˢ J, x v.1 * x v.2 := by
  rw [sq, sum_mul_sum, sum_product]

theorem flip (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) :
    trace4 I J A = trace4 J I (fun j i => A i j) := by
  unfold trace4
  rw [← sum_product' I I,← sum_product' J J]
  simp_rw [pair_sq]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  ring

theorem one_block (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) (x : κ → ℝ) :
    energy I J A x ^ 2 ≤ trace4 I J A * (∑ j ∈ J, x j ^ 2)^2 := by
  have eq : energy I J A x =
      ∑ u ∈ J ×ˢ J, (∑ i ∈ I, A i u.1 * A i u.2) * (x u.1 * x u.2) := by
    unfold energy
    simp_rw [pair_sq]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq,flip]
  refine (sum_mul_sq_le_sq_mul_sq (J ×ˢ J)
    (fun u => ∑ i ∈ I, A i u.1 * A i u.2) (fun u => x u.1 * x u.2)).trans ?_
  simp only [mul_pow]
  unfold trace4
  rw [pair_sq J (fun j => x j ^ 2), sum_product]

theorem grouped (B : Finset β) (I : β → Finset ι) (J : β → Finset κ)
    (A : ι → κ → ℝ) (x : κ → ℝ) :
    (∑ b ∈ B, energy (I b) (J b) A x)^2 ≤
      (∑ b ∈ B, trace4 (I b) (J b) A) * ∑ b ∈ B, (∑ j ∈ J b, x j ^ 2)^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    unfold trace4
    exact sum_nonneg fun k _ => sum_nonneg fun j _ => sq_nonneg _
  · exact fun i _ => sq_nonneg _
  · exact fun i _ => one_block _ _ _ _


section
variable [DecidableEq ι]

theorem block_trace (B : Finset β) (I : β → Finset ι) (J : β → Finset κ)
    (U : Finset ι) (V : Finset κ) (A : ι → κ → ℝ)
    (dis : (B : Set β).PairwiseDisjoint I)
    (rows : ∀ b ∈ B, I b ⊆ U)
    (cols : ∀ b ∈ B, J b ⊆ V)
    (supp : ∀ b ∈ B, ∀ i ∈ I b, ∀ j ∈ V, j ∉ J b → A i j = 0) :
    ∑ b ∈ B, trace4 (I b) (J b) A ≤ trace4 U V A := by
  let f := fun i => ∑ k ∈ U, (∑ j ∈ V, A i j * A k j)^2
  have sub : B.biUnion I ⊆ U := by
    intro i hi
    obtain ⟨b,hb,hi⟩ := mem_biUnion.mp hi
    exact rows b hb hi
  calc
    _ ≤ ∑ b ∈ B, ∑ i ∈ I b, f i := by
      apply sum_le_sum
      intro b hb
      unfold trace4
      apply sum_le_sum
      intro i hi
      unfold f
      have eq (k : ι) : ∑ j ∈ J b, A i j * A k j = ∑ j ∈ V, A i j * A k j := by
        apply sum_subset (cols b hb)
        intro j hj hj'
        rw [supp b hb i hi j hj hj',zero_mul]
      simp_rw [eq]
      exact sum_le_sum_of_subset_of_nonneg (rows b hb) (fun _ _ _ => sq_nonneg _)
    _ = ∑ i ∈ B.biUnion I, f i := (sum_biUnion dis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem assembled (B : Finset β) (I : β → Finset ι) (J : β → Finset κ)
    (U : Finset ι) (V : Finset κ) (A : ι → κ → ℝ) (x : κ → ℝ)
    (dis : (B : Set β).PairwiseDisjoint I)
    (rows : ∀ b ∈ B, I b ⊆ U)
    (cols : ∀ b ∈ B, J b ⊆ V)
    (supp : ∀ b ∈ B, ∀ i ∈ I b, ∀ j ∈ V, j ∉ J b → A i j = 0) :
    (∑ b ∈ B, energy (I b) (J b) A x)^2 ≤
      trace4 U V A * ∑ b ∈ B, (∑ j ∈ J b, x j ^ 2)^2 :=
  (grouped B I J A x).trans (mul_le_mul_of_nonneg_right
    (block_trace B I J U V A dis rows cols supp) (sum_nonneg fun _ _ => sq_nonneg _))

end
#print axioms block_trace
#print axioms assembled
#print axioms flip
#print axioms one_block
#print axioms grouped
end SymbolBlocks
