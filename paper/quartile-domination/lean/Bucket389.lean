import Ledger16_389

/-! Making a row from groups of positions. A singleton weak group on its
own can never help to satisfy the two-weak quota, so it is omitted. -/
open Finset
namespace WoW389.Pri
noncomputable section

namespace Row
variable {U : Type} [DecidableEq U] (A : Finset U) (j : U → ℕ) (F : Finset U)

def singles := A.filter fun z => j z = 1 ∧ z ∉ F
def many (B : Finset U) := if B.card = 1 then ∅ else B

omit [DecidableEq U] in
theorem many_sub (B : Finset U) : many B ⊆ B := by unfold many; split <;> simp

def make : Row U where
  strong := A \ singles A j F
  weak := many (singles A j F)
  j := j
  disj := disjoint_left.mpr fun _ hz hw => (mem_sdiff.mp hz).2 (many_sub _ hw)

theorem in_strong {z : U} :
    z ∈ (make A j F).strong ↔ z ∈ A ∧ (j z ≠ 1 ∨ z ∈ F) := by
  simp only [make,singles,mem_sdiff,mem_filter]
  tauto

theorem in_weak {z : U} (hz : z ∈ (make A j F).weak) :
    z ∈ A ∧ j z = 1 ∧ z ∉ F :=
  mem_filter.mp (many_sub _ hz)

theorem scope_sub : (make A j F).scope ⊆ A := by
  intro z hz
  exact (mem_union.mp hz).elim (fun h => ((in_strong _ _ _).mp h).1)
    (fun h => (in_weak _ _ _ h).1)

theorem make_profile {i k : ℕ}
    (hp : ∀ z ∈ A, 1 ≤ j z ∧ j z ≤ 3)
    (ht : ∑ z ∈ A, j z = k + i) (hk : 3 ≤ k+i) (hu : k ≤ 23)
    (hf : (i = 0 ∧ F = ∅) ∨ (i = 1 ∧
      (F = A ∨ ∃ z ∈ A, j z = 1 ∧ F = {z}))) :
    (make A j F).Profile i k (singles A j F).card := by
  let R := make A j F
  have hs : ∀ z ∈ R.strong, 1 ≤ R.j z ∧ R.j z ≤ 3 :=
    fun z hz => hp z ((in_strong A j F).mp hz).1
  refine ⟨hk,hu,hs,(fun _ hz => (in_weak _ _ _ hz).2.1),?_,?_,?_⟩
  · simp only [make,many]
    split <;> simp
  · have e : ∑ z ∈ R.strong, R.j z = R.num 1 + 2*R.num 2 + 3*R.num 3 := by
      rw [R.three_sum (fun z => z) hs]
      simp only [smul_eq_mul]
      ring
    have e' : ∑ z ∈ singles A j F, j z = (singles A j F).card := by
      rw [sum_congr rfl (g := fun _ => 1) (fun _ hz => (mem_filter.mp hz).2.1)]
      simp
    have g : ∑ z ∈ R.strong, R.j z + ∑ z ∈ singles A j F, j z = k+i :=
      (sum_sdiff (filter_subset _ _) : _ = ∑ z ∈ A, j z).trans ht
    rw [e,e'] at g
    change _ + R.num 1 + 2*R.num 2 + 3*R.num 3 = _
    omega
  · rcases hf with ⟨hi,rfl⟩|⟨hi,hf⟩
    · left
      refine ⟨hi,?_⟩
      have e : (make A j ∅).strong.filter (fun z => j z = 1) = ∅ := by
        ext z
        simp only [mem_filter,in_strong,notMem_empty,or_false]
        tauto
      change ((make A j ∅).strong.filter (fun z => j z = 1)).card = 0
      rw [e,card_empty]
    · right
      refine ⟨hi,?_⟩
      rcases hf with rfl|⟨z,hz,hj,rfl⟩
      · left
        simp [singles]
        exact fun _ h _ => h
      · right
        have e : (make A j {z}).strong.filter (fun y => j y = 1) = {z} := by
          ext y
          simp only [mem_filter,in_strong,mem_singleton]
          constructor
          · exact fun h => h.1.2.resolve_left (not_not.mpr h.2)
          · rintro rfl
            exact ⟨⟨hz,Or.inr rfl⟩,hj⟩
        change ((make A j {z}).strong.filter (fun y => j y = 1)).card = 1
        rw [e,card_singleton]

theorem profile_enough {i k u : ℕ} {R : Row U} (h : R.Profile i k u) : R.Enough ∅ := by
  rw [Enough,sdiff_empty,sdiff_empty]
  by_cases hs : 1 ≤ R.strong.card
  · exact Or.inl hs
  right
  have hz : R.strong = ∅ := card_eq_zero.mp (by omega)
  have hw := h.width
  simp [num,hz] at hw
  rw [h.count]
  have := h.lo
  split <;> omega

end Row
#print axioms Row.make_profile
end
end WoW389.Pri
