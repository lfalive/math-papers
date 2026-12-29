import WindowTiles
import RowDual
namespace PrimeRows.Tiles
open Finset
noncomputable section
variable {ι : Type} (I : Finset ι) (T : Finset ℕ) (f : ι → ℕ → ℂ)

def entry (Q : Finset ℕ) (p : ℕ) :=
  ∑ i ∈ I, ‖∑ n ∈ T with n-p ∈ Q, f i n‖ ^ 2
def proj (P Q : Finset ℕ) := ∑ p ∈ P, entry I T f Q p

variable {N H : ℕ} (P Q : Finset ℕ) (hh : 0 < H)
    (ht : T ⊆ Ico N (N+H)) (hq : 0 ∉ Q)
include hh ht hq in
theorem pointwise (p : ℕ) :
    entry I T f Q p = entry I T f (side Q N H (p/H)) p := by
  have he : T.filter (fun n => n-p ∈ Q) = T.filter (fun n => n-p ∈ side Q N H (p/H)) := by
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn,hm⟩
      obtain ⟨ha,hb⟩ := mem_Ico.mp (ht hn)
      have hp : n-p ≠ 0 := by intro e;rw [e] at hm;contradiction
      exact ⟨hn,member hh (by omega) (by omega) hm⟩
    rintro ⟨hn,hm⟩
    exact ⟨hn,(mem_filter.mp hm).1⟩
  simp only [entry,he]

include hh ht hq in
theorem localize :
    proj I T f P Q =
    ∑ b ∈ blocks P H, proj I T f (part P H b) (side Q N H b) := by
  have hc : Set.MapsTo (fun p => p/H) P (blocks P H) := fun x hx => mem_image_of_mem _ hx
  unfold proj
  rw [← sum_fiberwise_of_maps_to hc]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro p hp
  have he := pointwise I T f Q hh ht hq p
  rw [(mem_filter.mp hp).2] at he
  exact he

include hh ht hq in
theorem local_bound {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ b ∈ blocks P H, proj I T f (part P H b) (side Q N H b) ≤
       C * (side Q N H b).card) :
    proj I T f P Q ≤ C*(2*Q.card) := by
  rw [localize I T f P Q hh ht hq]
  apply le_trans (sum_le_sum bound)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  exact_mod_cast tallies (blocks P H) Q N H

#print axioms localize
#print axioms local_bound
end
end PrimeRows.Tiles
