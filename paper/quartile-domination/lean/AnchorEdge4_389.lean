import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge4_0 : allBelow (fun j => testEdge 4 (4+j) 0) 8 = true :=
  by decide +kernel
theorem edge4_1 : allBelow (fun j => testEdge 4 (4+j) 1) 8 = true :=
  by decide +kernel
theorem edge4_2 : allBelow (fun j => testEdge 4 (4+j) 2) 8 = true :=
  by decide +kernel

theorem cost4 {e t : ℕ} (he : 4 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 4 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge4_0 (e-4) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge4_1 (e-4) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge4_2 (e-4) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost4
end
end WoW389.Anchor
