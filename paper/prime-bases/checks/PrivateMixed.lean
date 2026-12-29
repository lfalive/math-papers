import PrivateExtract

namespace RecurrentBasis.Cube

open Finset
open scoped Classical

variable {U L : Finset ℕ} {f : ℕ → Trial} {D E t : ℕ}

lemma uneven (hp : 0 < D) (hn : ∀ i ∈ L, (f i).support.Nonempty)
    (hw : ∀ i ∈ L, (f i).support.card ≤ D)
    (hd : ∀ z, (L.filter fun i => z ∈ (f i).support).card ≤ E)
    (he : 0 < E) (hc : D * E * t ≤ L.card) :
    ∃ I ⊆ L, Local I f D ∧ t ≤ I.card := by
  let options := L.powerset.filter fun I => Sparse I f
  have ne : options.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩⟩
  obtain ⟨I,hi,hmax⟩ := exists_max_image options card ne
  obtain ⟨hil,hs⟩ := mem_filter.mp hi
  have hil' := mem_powerset.mp hil
  have low (z : ℕ) : (I.filter fun i => z ∈ (f i).support).card ≤ D := by
    apply le_trans _ hp
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,hza⟩ := mem_filter.mp ha
    obtain ⟨hb,hzb⟩ := mem_filter.mp hb
    by_contra hh
    exact disjoint_left.mp (hs a ha b hb hh) hza hzb
  refine ⟨I,hil',⟨hp,fun i h => hn i (hil' h),fun i h => hw i (hil' h),low⟩,?_⟩
  let F (z : ℕ) := L.filter fun i => z ∈ (f i).support
  let N (i : ℕ) := (f i).support.biUnion F
  have cov : L ⊆ I.biUnion N := by
    intro j hj
    by_cases h : j ∈ I
    · obtain ⟨z,hz⟩ := hn j hj
      exact mem_biUnion.mpr ⟨j,h,mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hj,hz⟩⟩⟩
    by_contra hno
    have hind (i : ℕ) (hi : i ∈ I) : Disjoint (f i).support (f j).support := by
      apply disjoint_left.mpr
      intro z hz hz'
      exact hno (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hj,hz'⟩⟩⟩)
    have hmem : insert j I ∈ options := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hj,hil'⟩),?_⟩
      intro a ha b hb hne
      rcases mem_insert.mp ha with rfl|hIa <;> rcases mem_insert.mp hb with rfl|hIb
      · exact (hne rfl).elim
      · exact (hind b hIb).symm
      · exact hind a hIa
      exact hs a hIa b hIb hne
    have hsize := hmax _ hmem
    rw [card_insert_of_notMem h] at hsize
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp he)
  apply (hc.trans (card_le_card cov)).trans
  rw [mul_comm (D*E)]
  apply manyUnion
  intro i hi
  exact (manyUnion (f i).support F E (fun z _ => hd z)).trans
    (Nat.mul_le_mul_right _ (hw i (hil' hi)))

end RecurrentBasis.Cube
