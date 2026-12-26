import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge9_0 : allBelow (fun j => testEdge 9 (9+j) 0) 3 = true :=
  by decide +kernel
theorem edge9_1 : allBelow (fun j => testEdge 9 (9+j) 1) 3 = true :=
  by decide +kernel
theorem edge9_2 : allBelow (fun j => testEdge 9 (9+j) 2) 3 = true :=
  by decide +kernel

theorem cost9 {e t : ℕ} (he : 9 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 9 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge9_0 (e-9) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge9_1 (e-9) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge9_2 (e-9) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost9
end
end WoW389.Anchor
