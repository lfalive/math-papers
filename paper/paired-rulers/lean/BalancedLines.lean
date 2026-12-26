import OldPairs
import RulerGrid
import Reciprocal
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers
def reflectSlot : Slot → Slot
  | .inr (.inr (.inr (.inl i))) => .inr (.inr (.inr (.inr i)))
  | .inr (.inr (.inr (.inr i))) => .inr (.inr (.inr (.inl i)))
  | t => t

lemma reflect_slot (V : Finset ℕ) (t : Slot) (ht : t ∈ slots V) :
    reflectSlot t ∈ slots V ∧ reflectSlot (reflectSlot t) = t := by
  rcases t with _|(_|(_|(_|_))) <;> simp_all [slots,reflectSlot]

lemma paired_slope (a b : ℕ) (f g : ℕ → ℕ) (i : Slot) :
    (build f i).1 ≠ 0 ∧ slope (build f i) ≠ 0 ∧
      (pull a b (build g (reflectSlot i))).1 ≠ 0 ∧
      slope (pull a b (build g (reflectSlot i))) = (slope (build f i))⁻¹ := by
  rcases i with _|(⟨_,_⟩|(⟨_,_⟩|(_|_))) <;> norm_num [build,reflectSlot,pull,slope]

#print axioms paired_slope
end JointGrid.Rulers
