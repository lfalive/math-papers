import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

/-! Prefer the edge with top bit one. At a dead end every even shorter
suffix state must have both outgoing edges used, by induction on the state. -/
open Finset
namespace BinaryDictionary

def mark (A : Finset ℕ) (v : ℕ) := if v ∈ A then 1 else 0
def atV (v w : ℕ) := if v = w then 1 else 0

structure Walk (M : ℕ) (A : Finset ℕ) (v : ℕ) : Prop where
  state : v < M
  edges : A ⊆ range (2*M)
  order : ∀ i < M, i ∈ A → i + M ∈ A
  balance : ∀ i < M, mark A (2*i) + mark A (2*i+1) + atV i 0 =
    mark A i + mark A (i+M) + atV i v

variable {M v e i : ℕ} {A : Finset ℕ}

theorem start (h : 0 < M) : Walk M ∅ 0 := by
  refine ⟨h,empty_subset _,by simp,?_⟩
  simp [mark]

theorem mark_le (A : Finset ℕ) (v : ℕ) : mark A v ≤ 1 := by
  unfold mark
  split <;> omega

theorem mark_add (he : e ∉ A) (i : ℕ) :
    mark (insert e A) i = mark A i + atV i e := by
  by_cases h : i=e
  · subst i
    simp [mark,atV,he]
  · simp [mark,atV,h]

theorem enters (i e : ℕ) : atV (2*i) e + atV (2*i+1) e = atV i (e/2) := by
  unfold atV
  split <;> split <;> split <;> omega

theorem leaves (hi : i < M) (hv : v < M) (he : e=v ∨ e=v+M) :
    atV i e + atV (i+M) e = atV i v := by
  unfold atV
  split <;> split <;> split <;> omega

theorem Walk.step (a : Walk M A v) (he : e=v ∨ e=v+M)
    (free : e ∉ A) (pref : e=v → v+M ∈ A) : Walk M (insert e A) (e/2) := by
  have hv := a.state
  refine ⟨by omega,insert_subset (mem_range.mpr (by omega)) a.edges,?_,?_⟩
  · intro i hi h
    rcases mem_insert.mp h with h|h
    · have ev : e=v := by omega
      have eq : i=v := by omega
      rw [eq]
      exact mem_insert_of_mem (pref ev)
    · exact mem_insert_of_mem (a.order i hi h)
  · intro i hi
    simp only [mark_add free]
    have := a.balance i hi
    have := enters i e
    have := leaves hi hv he
    omega

theorem Walk.closed (a : Walk M A v) (dead : v ∈ A) : v=0 := by
  by_contra h
  have he := a.balance v a.state
  simp only [atV,ite_eq_right h,ite_true,show mark A v = 1 from ite_eq_left dead,
      show mark A (v+M) = 1 from ite_eq_left (a.order _ a.state dead)] at he
  have := mark_le A (2*v)
  have := mark_le A (2*v+1)
  omega

theorem Walk.exhaust (a : Walk M A v) (dead : v ∈ A) : A = range (2*M) := by
  obtain rfl := a.closed dead
  have all (i : ℕ) (hi : i<M) : i ∈ A := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases h : i=0
      · rwa [h]
      have ht : i/2<M := by omega
      have hp := ih (i/2) (by omega) ht
      have he := a.balance _ ht
      rw [show mark A (i/2) = 1 from ite_eq_left hp,
          show mark A (i/2+M) = 1 from ite_eq_left (a.order _ ht hp)] at he
      have := mark_le A (2*(i/2))
      have := mark_le A (2*(i/2)+1)
      have hm : mark A i = 1 := by
        rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with h'|h'
        · exact (congrArg (mark A) h').trans (by omega)
        · exact (congrArg (mark A) h').trans (by omega)
      simpa [mark] using hm
  apply Subset.antisymm a.edges
  intro e he
  have h := mem_range.mp he
  by_cases hn : e<M
  · exact all _ hn
  · have hi : e-M < M := by omega
    simpa only [Nat.sub_add_cancel (le_of_not_gt hn)] using a.order _ hi (all _ hi)

end BinaryDictionary

#print axioms BinaryDictionary.start
#print axioms BinaryDictionary.mark_le
#print axioms BinaryDictionary.mark_add
#print axioms BinaryDictionary.enters
#print axioms BinaryDictionary.leaves
#print axioms BinaryDictionary.Walk.step
#print axioms BinaryDictionary.Walk.closed
#print axioms BinaryDictionary.Walk.exhaust
