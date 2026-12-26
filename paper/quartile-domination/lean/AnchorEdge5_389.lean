import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge5_0 : allBelow (fun j => testEdge 5 (5+j) 0) 7 = true :=
  by decide +kernel
theorem edge5_1 : allBelow (fun j => testEdge 5 (5+j) 1) 7 = true :=
  by decide +kernel
theorem edge5_2 : allBelow (fun j => testEdge 5 (5+j) 2) 7 = true :=
  by decide +kernel

theorem cost5 {e t : ℕ} (he : 5 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 5 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge5_0 (e-5) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge5_1 (e-5) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge5_2 (e-5) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost5
end
end WoW389.Anchor
