import AnchorEdge389

open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

theorem edge10_0 : allBelow (fun j => testEdge 10 (10+j) 0) 2 = true :=
  by decide +kernel
theorem edge10_1 : allBelow (fun j => testEdge 10 (10+j) 1) 2 = true :=
  by decide +kernel
theorem edge10_2 : allBelow (fun j => testEdge 10 (10+j) 2) 2 = true :=
  by decide +kernel

theorem cost10 {e t : ℕ} (he : 10 ≤ e ∧ e ≤ 11) (ht : t ≤ 2) :
    testEdge 10 e t = true := by
  obtain rfl|rfl|rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · have h := all_ok edge10_0 (e-10) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge10_1 (e-10) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h
  · have h := all_ok edge10_2 (e-10) (by omega)
    rwa [Nat.add_sub_of_le he.1] at h

#print axioms cost10
end
end WoW389.Anchor
