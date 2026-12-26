import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge3_0 : allBelow (fun j => testEdge 3 (3+j) 0) 9 = true :=
  by decide +kernel
theorem edge3_1 : allBelow (fun j => testEdge 3 (3+j) 1) 9 = true :=
  by decide +kernel
theorem edge3_2 : allBelow (fun j => testEdge 3 (3+j) 2) 9 = true :=
  by decide +kernel

theorem cost3 {e t : ℕ} (he : 3 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 3 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge3_0 (e-3) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge3_1 (e-3) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge3_2 (e-3) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost3
end
end WoW389.Anchor
