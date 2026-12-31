import ChUnion

open Finset
namespace ChainCount
variable {α : Type} [DecidableEq α] [Fintype α] {L : ℕ}

def loose (L j : ℕ) := peak j (2*L) + peak j (2*L)

def tight (L j : ℕ) := peak j (2*L) + (j.choose (j/2):ℤ) * peak j L

structure Good (u : α → Fin L → ℤ) : Prop where
  inj : ∀ i, Function.Injective (u i)
  pos : ∀ i x, 0 < u i x
  odd : ∀ i x, u i x % 2 = 1

theorem select {u v : α → Fin L → ℤ} (hu : Good u) (hv : Good v)
    (hl : 0 < L)
    (h : budget (Fintype.card α) L (loose L) < (L:ℤ)^Fintype.card α * 2) :
    ∃ z : α → Fin L, Reads (fun i => u i (z i)) ∧ Reads (fun i => v i (z i)) := by
  refine avoid hu.odd hv.odd (fun s _ => ?_) h
  rw [loose,mul_add]
  exact add_le_add ((sym_law hu.inj hu.pos hl s).bound _) ((sym_law hv.inj hv.pos hl s).bound _)

theorem select_tight {u v : α → Fin L → ℤ} {H X : ℤ} (hu : Good u) (hv : Good v)
    (hn : Narrow v H X) (hx : Fintype.card α * H < 2*X) (hl : 0 < L)
    (h : budget (Fintype.card α) L (tight L) < (L:ℤ)^Fintype.card α * 2) :
    ∃ z : α → Fin L, Reads (fun i => u i (z i)) ∧ Reads (fun i => v i (z i)) := by
  refine avoid hu.odd hv.odd (fun s _ => ?_) h
  have hs := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr s.card_le_univ) hn.1) hx
  rw [tight,mul_add,mul_left_comm _ (s.card.choose _ : ℤ)]
  exact add_le_add ((sym_law hu.inj hu.pos hl s).bound _) (small_sym hn hv.inj hl s hs)

end ChainCount

#print axioms ChainCount.select
#print axioms ChainCount.select_tight
