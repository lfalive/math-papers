import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge7_0 : allBelow (fun j => testEdge 7 (7+j) 0) 5 = true :=
  by decide +kernel
theorem edge7_1 : allBelow (fun j => testEdge 7 (7+j) 1) 5 = true :=
  by decide +kernel
theorem edge7_2 : allBelow (fun j => testEdge 7 (7+j) 2) 5 = true :=
  by decide +kernel

theorem cost7 {e t : ℕ} (he : 7 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 7 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge7_0 (e-7) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge7_1 (e-7) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge7_2 (e-7) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost7
end
end WoW389.Anchor
