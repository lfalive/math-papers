import Charge
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

lemma twice_cost_half (c : ℕ) : 2*(cost c / 2)=cost c := by
  have h : 2 ∣ cost c := by
    rcases Nat.even_or_odd c with ⟨m,rfl⟩|⟨m,rfl⟩
    · exact ⟨6*m^2 + 3*m + 1,by unfold cost; ring⟩
    exact ⟨6*m^2 + 9*m + 4,by unfold cost; ring⟩
  exact Nat.mul_div_cancel' h

lemma bin_two (h : ℕ) : 2*h.choose 2 + h = h^2 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem balance (h c : ℕ) :
    2 * budget h c + h * cost c = 2 * expense (c+h) := by
  have hh := twice_cost_half c
  induction h with
  | zero => simp [budget,rawFee]
  | succ h ih =>
    unfold budget rawFee at *
    rw [Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.choose_one_right]
    have ht := congrArg (fun v : ℕ => 6*v) (bin_two h)
    unfold expense cost at *
    linarith only [ih,hh,ht]

theorem exact_saving (h c : ℕ) :
    budget h c + h * (cost c / 2) = expense (c+h) := by
  have hp := congrArg (fun v : ℕ => h*v) (twice_cost_half c)
  linarith only [balance h c,hp]

theorem triple_better {c : ℕ} (h : 2 ≤ c) :
    budget 2 c < budget 1 (c+1) := by
  have h1 := balance 2 c
  have h2 := balance 1 (c+1)
  rw [show c+1+1=c+2 by omega] at h2
  unfold cost at h1 h2
  nlinarith

theorem six_rows : budget 2 3 = 92 ∧ budget 1 4 = 99 ∧ expense 5 = 130 := by decide

#print axioms exact_saving
#print axioms triple_better
#print axioms six_rows
end
end JointGrid.Multi
