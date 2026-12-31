import ChFast
import Mathlib.Tactic.IntervalCases

open Finset
namespace ChainCount

set_option maxRecDepth 2048

theorem tight_fourteen {n : ℕ} (h : n ≤ 14) :
    budget n 410287 (tight 410287) < (410287:ℤ)^n * 2 := by
  rw [← eval_tight]
  interval_cases n <;> decide +kernel

theorem loose_fourteen {n : ℕ} (h : n ≤ 14) :
    budget n 539637 (loose 539637) < (539637:ℤ)^n * 2 := by
  rw [← eval_loose]
  interval_cases n <;> decide +kernel

theorem tight_test :
    (410286:ℤ)^14 * 2 ≤ budget 14 410286 (tight 410286) := by
  rw [← eval_tight]
  decide +kernel

theorem loose_test :
    (539636:ℤ)^14 * 2 ≤ budget 14 539636 (loose 539636) := by
  rw [← eval_loose]
  decide +kernel

variable {α : Type} [DecidableEq α] [Fintype α]

theorem any_rows {u v : α → Fin 539637 → ℤ} (hu : Good u) (hv : Good v)
    (hc : Fintype.card α ≤ 14) :
    ∃ z : α → Fin 539637, Reads (fun i => u i (z i)) ∧ Reads (fun i => v i (z i)) :=
  select hu hv (by decide) (loose_fourteen hc)

theorem narrow_rows {u v : α → Fin 410287 → ℤ} {H X : ℤ} (hu : Good u) (hv : Good v)
    (hc : Fintype.card α ≤ 14) (hn : Narrow v H X) (hx : Fintype.card α * H < 2*X) :
    ∃ z : α → Fin 410287, Reads (fun i => u i (z i)) ∧ Reads (fun i => v i (z i)) :=
  select_tight hu hv hn hx (by decide) (tight_fourteen hc)

end ChainCount

#print axioms ChainCount.tight_fourteen
#print axioms ChainCount.loose_fourteen
#print axioms ChainCount.tight_test
#print axioms ChainCount.loose_test
#print axioms ChainCount.any_rows
#print axioms ChainCount.narrow_rows
