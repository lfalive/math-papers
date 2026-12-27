import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successful deletions for a family of active conflicts

Fix one assignment of endpoints. The family F consists of all active supports,
so that a subset succeeds exactly when it contains no member of F. The main
inequalities compare the incoming cost and its size-weighted analogue with
the numbers of successful deletions and ordered pairs of distinct deletions.
-/

noncomputable section
namespace PrimePairSieve.Sparse.Packing.Deletion

open Finset
variable {α : Type*} [DecidableEq α]

/-- The active supports contained in E. -/
def active (F : Finset (Finset α)) (E : Finset α) : Finset (Finset α) :=
  F.filter fun T => T ⊆ E

/-- The success indicator. -/
def success (F : Finset (Finset α)) (E : Finset α) : ℝ :=
  if active F E = ∅ then 1 else 0

/-- A row whose deletion leaves no active support. -/
def repairs (F : Finset (Finset α)) (E : Finset α) : Finset α :=
  E.filter fun i => active F (E.erase i) = ∅

/-- Number of new successes after one deletion. -/
def loss (F : Finset (Finset α)) (E : Finset α) : ℝ :=
  ∑ i ∈ E, (success F (E.erase i) - success F E)

/-- Ordered pairs of distinct successful deletions, discounting initial successes. -/
def neighbors (F : Finset (Finset α)) (E : Finset α) : ℝ :=
  ∑ i ∈ E, ∑ j ∈ E.erase i,
    (success F (E.erase i) * success F (E.erase j) - success F E)

/-- Sum of weighted incoming conflicts after a successful deletion. -/
def cost (F : Finset (Finset α)) (E : Finset α) (w : Finset α → ℝ) : ℝ :=
  ∑ i ∈ E, success F (E.erase i) * ∑ T ∈ (active F E).filter (i ∈ ·), w T

variable {F : Finset (Finset α)} {E T : Finset α} {i : α}

theorem mem_repairs :
    i ∈ repairs F E ↔ i ∈ E ∧ ∀ S ∈ active F E, i ∈ S := by
  simp only [repairs,mem_filter]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi, ?_⟩
    intro S hS
    by_contra hc
    obtain ⟨hF,hE⟩ := mem_filter.mp hS
    have hx : S ∈ active F (E.erase i) :=
      mem_filter.mpr ⟨hF,fun t ht =>
        mem_erase.mpr ⟨by rintro rfl; contradiction,hE ht⟩⟩
    simp [h] at hx
  · rintro ⟨hi,h⟩
    refine ⟨hi,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro S hS
    obtain ⟨hF,hE⟩ := mem_filter.mp hS
    have hiS := h S (mem_filter.mpr ⟨hF,hE.trans (erase_subset _ _)⟩)
    exact notMem_erase i E (hE hiS)

theorem repairs_subset (h : T ∈ active F E) : repairs F E ⊆ T :=
  fun _ hi => (mem_repairs.mp hi).2 T h

theorem repairs_of_unique (h : active F E = {T}) : repairs F E = T := by
  have hT : T ∈ active F E := h.symm ▸ mem_singleton_self T
  refine Subset.antisymm (repairs_subset hT) ?_
  intro i hi
  refine mem_repairs.mpr ⟨(mem_filter.mp hT).2 hi, ?_⟩
  intro S hS
  rw [h,mem_singleton] at hS
  exact hS.symm ▸ hi

theorem successful_count (F : Finset (Finset α)) (E : Finset α) :
    ∑ i ∈ E, success F (E.erase i) = ((repairs F E).card : ℝ) := by
  simp [success,repairs]

theorem cost_count (F : Finset (Finset α)) (E : Finset α) (w : Finset α → ℝ) :
    cost F E w = (repairs F E).card * ∑ T ∈ active F E, w T := by
  rw [← successful_count, sum_mul, cost]
  refine sum_congr rfl ?_
  intro i hi
  by_cases h : active F (E.erase i) = ∅
  · have hR : i ∈ repairs F E := mem_filter.mpr ⟨hi,h⟩
    rw [filter_true_of_mem (mem_repairs.mp hR).2]
  · simp [success,h]

theorem loss_count (h : (active F E).Nonempty) :
    loss F E = ((repairs F E).card : ℝ) := by
  have h0 : success F E = 0 := ite_eq_right h.ne_empty
  simpa only [loss,h0,sub_zero] using successful_count F E

theorem neighbors_count (h : (active F E).Nonempty) :
    neighbors F E = (repairs F E).card * ((repairs F E).card - 1 : ℝ) := by
  have h0 : success F E = 0 := ite_eq_right h.ne_empty
  simp only [neighbors,h0,sub_zero,← mul_sum]
  conv_rhs => lhs; rw [← successful_count]
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_erase_eq_sub hi,successful_count]
  unfold success
  split <;> simp


theorem ranks_lower (h : (active F E).Nonempty)
    (hs : ∀ S ∈ active F E, 2 ≤ S.card) :
    ((active F E).card : ℝ) - 1 ≤
      (∑ T ∈ active F E, ((T.card : ℝ) - 1)) - ((repairs F E).card - 1 : ℝ) := by
  obtain ⟨T,hT⟩ := h
  have h₁ : (∑ _S ∈ (active F E).erase T, (1 : ℝ)) ≤
      ∑ S ∈ (active F E).erase T, ((S.card : ℝ) - 1) := by
    refine sum_le_sum ?_
    intro S hS
    have h₂ : (2 : ℝ) ≤ S.card := by exact_mod_cast hs S (mem_of_mem_erase hS)
    linarith
  rw [sum_erase_eq_sub hT, sum_erase_eq_sub hT] at h₁
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₂ : ((repairs F E).card : ℝ) ≤ T.card := by
    exact_mod_cast card_le_card (repairs_subset hT)
  linarith

theorem ranks_upper (h : (active F E).Nonempty) (hr : (repairs F E).Nonempty)
    (hs : ∀ S ∈ active F E, S.card ≤ 4) :
    (∑ T ∈ active F E, ((T.card : ℝ) - 1)) - ((repairs F E).card - 1 : ℝ) ≤
      6 * (((active F E).card : ℝ) - 1) := by
  by_cases h₁ : (active F E).card = 1
  · obtain ⟨T,hT⟩ := card_eq_one.mp h₁
    rw [repairs_of_unique hT,hT]
    simp
  have h₂ : (2 : ℝ) ≤ (active F E).card := by
    have : 2 ≤ (active F E).card := by have := card_pos.mpr h; omega
    exact_mod_cast this
  have h₃ : (1 : ℝ) ≤ (repairs F E).card := by
    exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr hr)
  have h₄ : (∑ T ∈ active F E, ((T.card : ℝ) - 1)) ≤
      ∑ _T ∈ active F E, (3 : ℝ) := by
    refine sum_le_sum ?_
    intro S hS
    have h₅ : (S.card : ℝ) ≤ 4 := by exact_mod_cast hs S hS
    linarith
  simp only [sum_const,nsmul_eq_mul] at h₄
  linarith

/-- The union bound surplus and the discrepancy in its size-weighted analogue. -/
def surplus (F : Finset (Finset α)) (E : Finset α) : ℝ :=
  cost F E (fun _ => 1) - loss F E

def gap (F : Finset (Finset α)) (E : Finset α) : ℝ :=
  cost F E (fun T => (T.card : ℝ) - 1) - neighbors F E

theorem no_conflicts (h : active F E = ∅) :
    surplus F E = 0 ∧ gap F E = 0 := by
  have hi (i : α) : success F (E.erase i) = 1 := by
    unfold success
    refine ite_eq_left ?_
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro S hS
    obtain ⟨hF,hE⟩ := mem_filter.mp hS
    have h' : S ∈ active F E := mem_filter.mpr ⟨hF,hE.trans (erase_subset _ _)⟩
    simp [h] at h'
  have hg : success F E = 1 := by simp [success,h]
  simp [gap,surplus,cost_count,loss,neighbors,hi,hg,h]

/-- Pointwise inequalities for arbitrary finite systems of active supports. -/
theorem deletion_inequalities
    (hs : ∀ S ∈ active F E, 2 ≤ S.card ∧ S.card ≤ 4) :
    0 ≤ surplus F E ∧ surplus F E ≤ gap F E ∧ gap F E ≤ 6 * surplus F E := by
  by_cases h : active F E = ∅
  · obtain ⟨h₁,h₂⟩ := no_conflicts h
    simp [h₁,h₂]
  have ha := nonempty_iff_ne_empty.mpr h
  simp only [surplus,gap,cost_count,loss_count ha,neighbors_count ha,sum_const,
    nsmul_eq_mul,mul_one]
  by_cases hr : repairs F E = ∅
  · simp [hr]
  have h₀ : (0 : ℝ) ≤ (repairs F E).card := by positivity
  have h₁ : (1 : ℝ) ≤ (active F E).card := by
    exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ha)
  have h₂ := ranks_lower ha (fun S hS => (hs S hS).1)
  have h₃ := ranks_upper ha (nonempty_iff_ne_empty.mpr hr) (fun S hS => (hs S hS).2)
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ h₀]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₂ h₀]
  · linarith [mul_le_mul_of_nonneg_left h₃ h₀]


/-- The same bounds under any finite weighted average of assignments and label sets. -/
theorem weighted_deletion_inequalities {β : Type*} (B : Finset β)
    (A : β → Finset (Finset α)) (U : β → Finset α) (w : β → ℝ)
    (hw : ∀ b ∈ B, 0 ≤ w b)
    (hs : ∀ b ∈ B, ∀ S ∈ active (A b) (U b), 2 ≤ S.card ∧ S.card ≤ 4) :
    let a := ∑ b ∈ B, w b * surplus (A b) (U b)
    let z := ∑ b ∈ B, w b * gap (A b) (U b)
    0 ≤ a ∧ a ≤ z ∧ z ≤ 6 * a := by
  dsimp only
  have hh b hb := deletion_inequalities (hs b hb)
  constructor
  · exact sum_nonneg fun b hb => mul_nonneg (hw b hb) (hh b hb).1
  constructor
  · exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hh b hb).2.1 (hw b hb)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro b hb
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh b hb).2.2 (hw b hb)

#print axioms mem_repairs
#print axioms successful_count
#print axioms loss_count
#print axioms neighbors_count
#print axioms cost_count
#print axioms deletion_inequalities
#print axioms weighted_deletion_inequalities

end PrimePairSieve.Sparse.Packing.Deletion
