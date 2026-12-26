import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge8_0 : allBelow (fun j => testEdge 8 (8+j) 0) 4 = true :=
  by decide +kernel
theorem edge8_1 : allBelow (fun j => testEdge 8 (8+j) 1) 4 = true :=
  by decide +kernel
theorem edge8_2 : allBelow (fun j => testEdge 8 (8+j) 2) 4 = true :=
  by decide +kernel

theorem cost8 {e t : ℕ} (he : 8 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 8 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge8_0 (e-8) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge8_1 (e-8) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge8_2 (e-8) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost8
end
end WoW389.Anchor
