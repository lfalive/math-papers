import Incident
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

/-- h counts the other new rows, c the old rows touching the given row. -/
def rawFee (h c : ℕ) := h*(cost c/2) + h.choose 2*(6*(c+1)) + h.choose 3*6
def budget (h c : ℕ) := expense c + rawFee h c

omit [RulerLists family] in
lemma cost_mono {s t : ℕ} (h : s ≤ t) : cost s ≤ cost t := by unfold cost;gcongr

lemma fee_bound [Fintype ι] (r : ℕ) (ρ : ι → ℕ) (T : Finset ℕ) (i : ι)
    {c : ℕ} (hc : (touch r T (ρ i)).card ≤ c) :
    load r ρ T i ≤ rawFee (Fintype.card ι-1) c := by
  let V := localOld r ρ T
  have hv (U : Finset ι) (hi : i ∈ U) : (V U).card ≤ c :=
    (card_le_card (old_by_touch T hi)).trans hc
  have h2 := fee_cap r ρ 2 (by decide) i (fun U => (slots (V U)).card) (cost c/2) (by
    intro U _ hi
    have := (slot_count (V U)).trans (cost_mono (hv U hi))
    omega)
  have h3 := fee_cap r ρ 3 (by decide) i (fun U => 6*((V U).card+1)) (6*(c+1)) (by
    intro U _ hi
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hv U hi) _))
  have h4 := fee_cap r ρ 4 (by decide) i (fun _ => 6) 6 (fun _ _ _ => le_rfl)
  unfold load rawFee
  simp only [Finsupp.add_apply]
  apply Nat.add_le_add (Nat.add_le_add _ h3) h4
  simpa only [show 2-1=(1:ℕ) by decide,Nat.choose_one_right] using h2

theorem pressure_bound {T B : Finset ℕ} {r : ℕ} (i : B)
    {c : ℕ} (hc : (touch r T (pos B i)).card ≤ c) :
    pressure r T B i ≤ budget (B.card-1) c := by
  have h := fee_bound r (pos B) T i hc
  rw [Fintype.card_coe] at h
  exact Nat.add_le_add (expense_le hc) h

theorem block_size (r : ℕ) (B T : Finset ℕ) (i : B) :
    pressure r T B i ≤ budget (B.card-1) T.card :=
  pressure_bound i (card_le_card (filter_subset _ _))

#print axioms fee_bound
#print axioms pressure_bound
#print axioms block_size
end
end JointGrid.Multi
