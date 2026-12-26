import RulerResidual
namespace JointGrid.Multi
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

structure Clean (V : Finset ℕ) (z : ι → ℕ) (I : Finset ι) : Prop where
  one : ∀ i ∈ I, Pass V (z i)
  two : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Unblocked V (z i) (z j)
  three : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k →
    z i+z j ≠ z k+z k ∧ ∀ u ∈ V, z i+z j ≠ z k+u
  four : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I, i ≠ j → i ≠ k → i ≠ l →
    j ≠ k → j ≠ l → k ≠ l → z i + z j ≠ z k + z l

variable {V : Finset ℕ} {I : Finset ι} {z : ι → ℕ} {a : ι}

lemma Clean.more_two (h : Clean V z (insert a I)) (ha : a ∉ I)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (he : i ≠ j) :
    Unblocked (insert (z a) V) (z i) (z j) := by
  have ia : i ≠ a := fun e => ha (e ▸ hi)
  have ja : j ≠ a := fun e => ha (e ▸ hj)
  have ha' := mem_insert_self a I
  have hi' : i ∈ insert a I := mem_insert_of_mem hi
  have hj' : j ∈ insert a I := mem_insert_of_mem hj
  have h2 := h.two _ hi' _ hj' he
  have h3 := h.three _ hi' _ hj' _ ha' he ia ja
  have h4 := h.three _ hi' _ ha' _ hj' ia he ja.symm
  have h5 := h.three _ hj' _ ha' _ hi' ja he.symm ia.symm
  refine ⟨h2.ne,?_,?_,?_,?_⟩
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact h3.1
    · exact h3.2 _ hy
    · rw [add_comm x]
      exact h3.2 _ hx
    exact h2.sum _ hx _ hy
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact fun e => h2.ne (Nat.add_right_cancel e)
    · exact (h5.2 _ hy).symm
    · exact h4.2 _ hx
    exact h2.diff _ hx _ hy
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact h5.1.symm
    exact h2.left _ hx
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact h4.1.symm
  exact h2.right _ hx

lemma Clean.move (h : Clean V z (insert a I)) (ha : a ∉ I) :
    Clean (insert (z a) V) z I := by
  have sub : I ⊆ insert a I := subset_insert _ _
  have hn (i : ι) (hi : i ∈ I) : i ≠ a := fun he => ha (he ▸ hi)
  have ha' := mem_insert_self a I
  refine ⟨?_,fun _ hi _ hj he => h.more_two ha hi hj he,?_,?_⟩
  · intro i hi
    exact pass_joint (h.one _ (sub hi)) (h.two _ (sub hi) a ha' (hn _ hi)) (Subset.refl _)
  · intro i hi j hj k hk hij hik hjk
    have ht := h.three _ (sub hi) _ (sub hj) _ (sub hk) hij hik hjk
    refine ⟨ht.1,?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact h.four _ (sub hi) _ (sub hj) _ (sub hk) _ ha' hij hik (hn _ hi) hjk (hn _ hj) (hn _ hk)
    exact ht.2 _ hu
  exact fun _ hi _ hj _ hk _ hl => h.four _ (sub hi) _ (sub hj) _ (sub hk) _ (sub hl)

theorem Clean.axis {f : ℕ → ℕ} {T : Finset ℕ} {ρ : ι → ℕ}
    (h : Clean (T.image f) (f ∘ ρ) I) (ht : Axis f T) :
    Axis f (T ∪ I.image ρ) := by
  induction I using Finset.induction generalizing T with
  | empty => simpa using ht
  | @insert i I hi ih =>
    have h1 : Axis f (insert (ρ i) T) := pass_axis ht (h.one _ (mem_insert_self i I))
    have h2 : Clean ((insert (ρ i) T).image f) (f ∘ ρ) I := by
      rw [image_insert]
      exact h.move hi
    simpa only [image_insert,insert_union,union_insert] using ih h2 h1

#print axioms Clean.more_two
#print axioms Clean.move
#print axioms Clean.axis
end
end JointGrid.Multi
