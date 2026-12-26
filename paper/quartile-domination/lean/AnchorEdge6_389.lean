import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge6_0 : allBelow (fun j => testEdge 6 (6+j) 0) 6 = true :=
  by decide +kernel
theorem edge6_1 : allBelow (fun j => testEdge 6 (6+j) 1) 6 = true :=
  by decide +kernel
theorem edge6_2 : allBelow (fun j => testEdge 6 (6+j) 2) 6 = true :=
  by decide +kernel

theorem cost6 {e t : ℕ} (he : 6 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 6 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge6_0 (e-6) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge6_1 (e-6) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge6_2 (e-6) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost6
end
end WoW389.Anchor
