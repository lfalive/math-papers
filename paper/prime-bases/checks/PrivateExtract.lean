import PrivateCube
import Mathlib.Data.Finset.Max

namespace RecurrentBasis.Cube

open Finset
open scoped Classical

lemma manyUnion {α β : Type} [DecidableEq β]
    (I : Finset α) (S : α → Finset β) (m : ℕ)
    (hs : ∀ i ∈ I, (S i).card ≤ m) :
    (I.biUnion S).card ≤ I.card*m := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hh := ih (fun j hj => hs j (mem_insert_of_mem hj))
    have hc := hs i (mem_insert_self _ _)
    rw [card_insert_of_notMem hi,biUnion_insert,add_mul,one_mul]
    have hd := card_union_le (S i) (I.biUnion S)
    omega

structure Local (L : Finset ℕ) (f : ℕ → Trial) (D : ℕ) : Prop where
  pos : 0 < D
  inhabited : ∀ i ∈ L, (f i).support.Nonempty
  width : ∀ i ∈ L, (f i).support.card ≤ D
  degree : ∀ z, (L.filter fun i => z ∈ (f i).support).card ≤ D

variable {U L : Finset ℕ} {f : ℕ → Trial} {D : ℕ}

lemma extract (hl : Local L f D) :
    ∃ I ⊆ L, Sparse I f ∧ L.card ≤ I.card*D^2 := by
  let options := L.powerset.filter fun I => Sparse I f
  have ne : options.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩⟩
  obtain ⟨I,hi,hmax⟩ := exists_max_image options card ne
  obtain ⟨hil,hd⟩ := mem_filter.mp hi
  have hil' := mem_powerset.mp hil
  refine ⟨I,hil',hd,?_⟩
  let E (z : ℕ) := L.filter fun i => z ∈ (f i).support
  let N (i : ℕ) := (f i).support.biUnion E
  have cov : L ⊆ I.biUnion N := by
    intro j hj
    by_cases h : j ∈ I
    · obtain ⟨z,hz⟩ := hl.inhabited j hj
      exact mem_biUnion.mpr ⟨j,h,mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hj,hz⟩⟩⟩
    by_contra hno
    have hn (i : ℕ) (hi : i ∈ I) : Disjoint (f i).support (f j).support := by
      apply disjoint_left.mpr
      intro z hz hz'
      exact hno (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hj,hz'⟩⟩⟩)
    have hmem : insert j I ∈ options := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hj,hil'⟩),?_⟩
      intro a ha b hb hne
      rcases mem_insert.mp ha with rfl|hIa <;> rcases mem_insert.mp hb with rfl|hIb
      · exact (hne rfl).elim
      · exact (hn b hIb).symm
      · exact hn a hIa
      exact hd a hIa b hIb hne
    have hsize := hmax _ hmem
    rw [card_insert_of_notMem h] at hsize
    omega
  apply (card_le_card cov).trans
  apply manyUnion
  intro i hi
  rw [pow_two]
  exact (manyUnion (f i).support E D (fun z _ => hl.degree z)).trans
    (Nat.mul_le_mul_right _ (hl.width i (hil' hi)))

lemma bound (hl : Local L f D) (hu : ∀ j ∈ L, (f j).support ⊆ U)
    {t : ℕ} (ht : D^2*2^D*t ≤ L.card) :
    2^t * (misses U L f).card ≤ U.powerset.card := by
  obtain ⟨I,hi,hd,hc⟩ := extract hl
  apply (Nat.mul_le_mul_left _ (card_le_card (fewer hi))).trans
  apply blocks t hd (fun i h => hu i (hi h)) (M := 2^D)
  · exact fun i h => Nat.pow_le_pow_right (by decide) (hl.width i (hi h))
  · exact Nat.two_pow_pos _
  have hh := ht.trans hc
  rw [mul_assoc,mul_comm I.card] at hh
  exact Nat.le_of_mul_le_mul_left hh (pow_pos hl.pos _)

end RecurrentBasis.Cube
