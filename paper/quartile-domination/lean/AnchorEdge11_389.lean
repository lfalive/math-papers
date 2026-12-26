import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge11_0 : allBelow (fun j => testEdge 11 (11+j) 0) 1 = true :=
  by decide +kernel
theorem edge11_1 : allBelow (fun j => testEdge 11 (11+j) 1) 1 = true :=
  by decide +kernel
theorem edge11_2 : allBelow (fun j => testEdge 11 (11+j) 2) 1 = true :=
  by decide +kernel

theorem cost11 {e t : ℕ} (he : 11 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 11 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge11_0 (e-11) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge11_1 (e-11) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge11_2 (e-11) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost11
end
end WoW389.Anchor
