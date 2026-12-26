import FieldDegree
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

variable {A K : Finset ℝ} {t o : ℝ}

def Pivots (F : Type*) [Field F] [Algebra F ℝ] (U : Finset Point) (o : ℝ) : Set ℝ :=
  { t | ∃ k l, Gap F t (U.image Prod.snd) k l ∧
    (row U l).Nonempty ∧ (row U k).Nonempty ∧ o ∈ row U l ∪ row U k ∧
    space F (U.image Prod.fst) o ≤ space F (row U l ∪ row U k) o }

theorem no_odd_stable {U : Finset Point} (hs : ¬ HasOdd U) (ht : t ∈ Pivots F U o) :
    Stable (space F (U.image Prod.fst) o) t := by
  obtain ⟨_,_,h,hl,hk,ho,hw⟩ := ht
  exact stable_of_le (hw.trans (row_obstruction h hl hk ho hs))

theorem no_odd_divides {U : Finset Point} (hs : ¬ HasOdd U)
    {T : Set ℝ} (ht : T ⊆ Pivots F U o) :
    finrank F (IntermediateField.adjoin F T) ∣ finrank F (space F (U.image Prod.fst) o) :=
  degree_divides fun _ h => no_odd_stable hs (ht h)

theorem no_grid_stable (ho : o ∈ A) (hs : ¬ HasOdd (A.product K))
    (ht : Isolated F t K) : Stable (space F A o) t := by
  obtain ⟨k,hk,l,hl,hne,h⟩ := ht
  have ha : A.Nonempty := ⟨_,ho⟩
  have he : (A.product K).image Prod.snd = K := by ext; simp;exact fun _ => ha
  have hf : (A.product K).image Prod.fst = A := by
    have hn : K.Nonempty := ⟨_,hl⟩
    ext; simp;exact fun _ => hn
  have eg (i : ℝ) (h : i ∈ K) : row (A.product K) i = A := by
    ext; rw [row_iff];simp [h]
  have hv : t ∈ Pivots F (A.product K) o := by
    refine ⟨k,l,?_⟩
    rw [he,hf,eg l hl,eg k hk,union_idempotent]
    exact ⟨⟨hne,h⟩,ha,ha,ho,le_rfl⟩
  have hw := no_odd_stable hs hv
  rwa [hf] at hw

theorem stack_divisibility (P : Finset Point) (K : Finset ℝ)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (ho : o ∈ P.image (coord a b))
    (ht : Isolated F t K)
    (hnd : ¬ (minpoly F t).natDegree ∣ finrank F (space F (P.image (coord a b)) o)) :
    OddSpatial (prism P K) := by
  rw [prism,←coe_image]
  apply lift_to_space _ hab
  rw [flat_prism]
  by_contra hn
  exact hnd (single_degree (no_grid_stable ho hn ht))

theorem stack_joint (P : Finset Point) (K : Finset ℝ)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (ho : o ∈ P.image (coord a b))
    {T : Set ℝ} (ht : ∀ t ∈ T, Isolated F t K)
    (hnd : ¬ finrank F (IntermediateField.adjoin F T) ∣
      finrank F (space F (P.image (coord a b)) o)) :
    OddSpatial (prism P K) := by
  rw [prism,←coe_image]
  apply lift_to_space _ hab
  rw [flat_prism]
  by_contra hn
  exact hnd (degree_divides fun _ h => no_grid_stable ho hn (ht _ h))

#print axioms no_odd_stable
#print axioms no_odd_divides
#print axioms no_grid_stable
#print axioms stack_divisibility
#print axioms stack_joint
end
end StackPencil
