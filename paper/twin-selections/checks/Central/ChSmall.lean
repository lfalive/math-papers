import ChThree

open Finset
namespace ChainCount

def tri (L j : ℕ) := third j * peak j L + (j.choose (j/2):ℤ) * peak j L

def triEval (n L : ℕ) :=
  loop (fun j => if live j then (bin n j:ℤ) *
    ((L:ℤ)^(n-j) * (third j * fast L j + (bin j (j/2):ℤ) * fast L j)) else 0) (n+1)

theorem eval_tri (n L : ℕ) : triEval n L = budget n L (tri L) := by
  simp only [triEval,loop_sum,bin_eq,fast_eq,budget,tri]

variable {α : Type} [DecidableEq α] [Fintype α] {L : ℕ}

theorem select_tri {u v : α → Fin L → ℤ} {H X : ℤ} (hu : Good u) (hv : Good v)
    (hm : ∀ i x, u i x%3≠0) (hn : Narrow v H X) (hx : Fintype.card α * H < 2*X)
    (hl : 0 < L)
    (h : budget (Fintype.card α) L (tri L) < (L:ℤ)^Fintype.card α * 2) :
    ∃ z : α → Fin L, Reads (fun i => u i (z i)) ∧ Reads (fun i => v i (z i)) := by
  refine avoid hu.odd hv.odd (fun s _ => ?_) h
  have hs := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr s.card_le_univ) hn.1) hx
  rw [tri,mul_add,mul_left_comm _ (third s.card),mul_left_comm _ (s.card.choose _ : ℤ)]
  exact add_le_add (reduced hu hm hl s) (small_sym hn hv.inj hl s hs)

set_option maxRecDepth 4096

theorem tri_fourteen {n : ℕ} (h : n ≤ 14) :
    budget n 321787 (tri 321787) < (321787:ℤ)^n * 2 := by
  rw [←eval_tri]
  interval_cases n <;> decide +kernel

theorem tri_test :
    (321786:ℤ)^14 * 2 ≤ budget 14 321786 (tri 321786) := by
  rw [←eval_tri]
  decide +kernel

theorem tri_cost :
    budget 14 321787 (tri 321787) =
      255262858547803297226611541145194264626453591528088288527967919667170543021340 := by
  rw [←eval_tri]
  decide +kernel

theorem tri_rows {u v : α → Fin 321787 → ℤ} {H X : ℤ} (hu : Good u) (hv : Good v)
    (hm : ∀ i x, u i x%3≠0) (hc : Fintype.card α ≤ 14)
    (hn : Narrow v H X) (hx : Fintype.card α * H < 2*X) :
    ∃ z : α → Fin 321787, Reads (fun i => u i (z i)) ∧ Reads (fun i => v i (z i)) :=
  select_tri hu hv hm hn hx (by decide) (tri_fourteen hc)

end ChainCount

#print axioms ChainCount.eval_tri
#print axioms ChainCount.select_tri
#print axioms ChainCount.tri_fourteen
#print axioms ChainCount.tri_test
#print axioms ChainCount.tri_cost
#print axioms ChainCount.tri_rows
