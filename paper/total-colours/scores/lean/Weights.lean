import Residual
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000
open SimpleGraph
variable {G : SimpleGraph V} {r b : V → ℕ}

variable {A : Mat V} {c : V → ℕ}

def RealTable (A : Mat V) (c : V → ℕ) (w : V → V → ℝ) :=
  (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j ≤ (tick (A i j) : ℝ)) ∧
  (∀ i, ∑ j, w i j = (c i : ℝ)) ∧ (∀ j, ∑ i, w i j = (c j : ℝ))

lemma cuts_of_real {w : V → V → ℝ} (h : RealTable A c w) : Cuts A c := by
  intro S T
  have h1 : (∑ i ∈ S, ∑ j ∈ T, w i j) ≤ ∑ j ∈ T, (c j : ℝ) := by
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [←h.2.2.2 j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => h.1 i j
  have h2 : (∑ i ∈ S, ∑ j ∈ Tᶜ, w i j) ≤ ∑ i ∈ S, ∑ j ∈ Tᶜ, (tick (A i j) : ℝ) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => h.2.1 i j
  have h3 := add_le_add h1 h2
  rw [←sum_add_distrib] at h3
  simp only [sum_add_sum_compl,h.2.2.1] at h3
  unfold area
  exact_mod_cast h3

theorem real_iff (hs : Paired A) (hl : ∀ i, A i i) :
    (∃ w, RealTable A c w) ↔ ∃ D, Fits A D c ∧ Paired D := by
  constructor
  · rintro ⟨w,hw⟩
    exact (withLoops_iff hs hl).mpr (cuts_of_real hw)
  · rintro ⟨D,hD,_⟩
    refine ⟨fun i j => (tick (D i j) : ℝ),fun _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
    · intro i j
      by_cases he : D i j
      · simp [tick,he,hD.1 he]
      · simpa only [tick,ite_eq_right he,Nat.cast_zero] using (Nat.cast_nonneg (α := ℝ) (tick (A i j)))
    · intro i
      rw [←hD.2.1,row_eq]
      simp
    · intro j
      rw [←hD.2.2,col_eq]
      simp

theorem fractional_scores [DecidableRel G.Adj] (ht : goodTotals G r b) (hs : sep G r b)
    (hr : ∀ i, row (tie G b) i ≤ r i) :
    Painted G r b ↔ ∃ w, RealTable (loose G r b) (freeQuota G r b) w := by
  rw [fixedScore_iff,real_iff loose_symm (fun _ => Or.inl rfl),
    exact_factor loose_symm (fun _ => Or.inl rfl)]
  exact ⟨fun h => h.2.2.2,fun h => ⟨ht,hs,hr,h⟩⟩

#print axioms real_iff
#print axioms fractional_scores
end
end FixedTotals
