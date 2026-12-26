import Mathlib.Data.Nat.Basic
namespace WoW389

def numF (t d i : ℕ) :=
  50^d - (t + (d-i)*(50-t))*t^(d-1)

def accu (t : ℕ) : ℕ → ℕ
  | 0 => 10^110
  | d+1 => if 3 ≤ d then
      (accu t d * numF t d 0 * numF t d 1 ^ d) / (50^d * (50^d)^d)
    else accu t d

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem prefix42 : 3 * 10^110 * 108^63 ≤ 2 * accu 42 90 * 1000^63 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem prefix43 : 3 * 10^110 * 50^63 ≤ 2 * accu 43 90 * 1000^63 := by
  decide +kernel
end WoW389
#print axioms WoW389.prefix42
#print axioms WoW389.prefix43
