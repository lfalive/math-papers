import DigitChain

namespace DigitWindow
open Finset

variable {u : ℕ}
def slots (u : ℕ) (I : Finset ℕ) : Finset (Fin (u+2)) :=
  univ.filter fun i => 0 < i.val ∧ i.val-1 ∈ marked I

def flips (x : Fin (u+2) → Bool) : Finset ℕ :=
  (range (u+1)).filter fun j => ∃ h : j+1 < u+2, changeBits x ⟨j+1,h⟩

def hit (I E : Finset ℕ) := (I.filter (fun i => i ∈ E ∨ i+1 ∈ E)).card

theorem slots_card {I : Finset ℕ} (h : I ⊆ range u) :
    (slots u I).card = (marked I).card := by
  apply card_bij (fun i _ => i.val-1)
  · intro i hi
    exact (mem_filter.mp hi).2.2
  · intro i hi j hj e
    have := (mem_filter.mp hi).2.1
    have := (mem_filter.mp hj).2.1
    exact Fin.ext (by omega)
  · intro j hj
    have he : j < u+1 := by
      rcases mem_union.mp hj with ht|ht
      · exact (mem_range.mp (h ht)).trans (Nat.lt_succ_self _)
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      exact Nat.succ_lt_succ (mem_range.mp (h ha))
    exact ⟨⟨j+1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simp [hj]⟩,by simp⟩

theorem slots_hit (I : Finset ℕ) (x : Fin (u+2) → Bool) :
    ((slots u I).filter (fun i => changeBits x i)).card ≤ 2 * hit I (flips x) := by
  apply le_trans _ (missed_edges I (flips x))
  apply card_le_card_of_injOn (fun i => i.val-1)
  · intro i hi
    have h := (mem_filter.mp (mem_filter.mp hi).1).2
    have he := (mem_filter.mp hi).2
    dsimp only
    refine mem_inter.mpr ⟨h.2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    refine ⟨by omega,?_⟩
    rwa [show (⟨i.val-1+1,by omega⟩:Fin (u+2)) = i by ext; simp;omega]
  intro i hi j hj e
  dsimp only at e
  have := (mem_filter.mp (mem_filter.mp hi).1).2.1
  have := (mem_filter.mp (mem_filter.mp hj).1).2.1
  exact Fin.ext (by omega)

/-- High moment bound after coding each rational by its first u+2 digits.
The input bound only charges indices having a change among their next three digits. -/
theorem local_moment {α : Type} [DecidableEq α] (a : Finset α)
    (I : Finset ℕ) (hi : I ⊆ range u) (bits : α → Fin (u+2) → Bool)
    (hp : Set.InjOn bits a) (g : α → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : ∀ z ∈ a, g z ≤ r ^ (2 * hit I (flips (bits z)))) :
    ∑ z ∈ a, g z ≤ (1+r)^(marked I).card * 2^(u+2-(marked I).card) := by
  rw [← slots_card hi]
  refine prefix_bound a (slots u I) bits hp g hr ?_
  intro z hz
  exact le_trans (h z hz) (pow_le_pow_of_le_one hr hr' (slots_hit I (bits z)))

#print axioms local_moment
end DigitWindow
