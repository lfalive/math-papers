import TwinLines
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def duoCost (V S : Finset ℕ) := 2*duoPrice V S

def AllTwo (r : ι → ℕ) (V S : Finset ℕ) (U : Finset ι) (x : ι → ℝ) :=
  ∀ i j, i ≠ j → ({i,j} : Finset ι)=U → ∀ s t,
    Duo V S (r i) (r j) (val r x i s) (val r x j t)

theorem payTwo {U : Finset ι} (r : ι → ℕ) (V S : Finset ℕ) (hu : U.card=2) :
    Pay (duoCost V S • once U) (AllTwo r V S U) := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hu
  apply (orientations _ _ _ (duo_one hab r V S)).mono
  intro x hx
  have ha (s t) : Duo V S (r a) (r b) (val r x a s) (val r x b t) := by
    cases s
    · exact (hx t).1
    · simpa using (hx (!t)).2.swap
  intro i j hij h s t
  have hi : i=a ∨ i=b := by
    have hi : i ∈ ({i,j} : Finset ι) := by simp
    simpa only [h,mem_insert,mem_singleton] using hi
  have hj : j=a ∨ j=b := by
    have hj : j ∈ ({i,j} : Finset ι) := by simp
    simpa only [h,mem_insert,mem_singleton] using hj
  rcases hi with rfl|rfl <;> rcases hj with hj|hj <;> subst j
  · exact (hij rfl).elim
  · exact ha _ _
  · exact (ha _ _).swap
  · exact (hij rfl).elim

theorem duo_bound (V S : Finset ℕ) :
    duoCost V S ≤ cost V.card + 2*S.card + 4*V.card + 6 := by
  unfold duoCost duoPrice
  have := cross_bound V
  omega

#print axioms payTwo
#print axioms duo_bound
end
end JointGrid.Whole
