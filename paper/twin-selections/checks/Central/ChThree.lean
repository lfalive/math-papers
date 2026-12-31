import ChTwist

open Finset
namespace ChainCount

/-! The number of sign sequences with total zero modulo three.
The binomial form is convenient for exact kernel evaluation. -/
def third (j : ℕ) : ℤ :=
  loop (fun t => if (2*t)%3=j%3 then (bin j t:ℤ) else 0) (j+1)

variable {α : Type} [DecidableEq α] [Fintype α] {L : ℕ}

omit [Fintype α] in
theorem total_mod {u : α → Fin L → ℤ} (hu : ∀ i x, u i x % 3 = 1)
    {s B : Finset α} (hb : B ⊆ s) {z : α → Fin L} (hz : total u s B z = 0) :
    (2*B.card)%3=s.card%3 := by
  have hm (t : Finset α) : ((∑ i ∈ t, u i (z i)) - t.card) % 3 = 0 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      have := hu i (z i)
      omega
  have hd : Disjoint B (s \ B) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have he := sign_union u z hd
  rw [union_sdiff_of_subset hb,hz] at he
  have := hm B
  have := hm (s \ B)
  have := card_sdiff_add_card_eq_card hb
  omega

theorem mod_sym {u : α → Fin L → ℤ} (hu : ∀ i x, u i x % 3 = 1)
    (hi : ∀ i, Function.Injective (u i)) (hl : 0<L) (s : Finset α) :
    sym s u 0 ≤ third s.card * ((L:ℤ)^(Fintype.card α-s.card) * peak s.card L) := by
  unfold sym third
  rw [sum_powerset,loop_sum,sum_mul]
  apply sum_le_sum
  intro t _
  by_cases h : (2*t)%3=s.card%3
  · rw [ite_eq_left h,bin_eq]
    have hle := (s.powersetCard t).sum_le_card_nsmul
      (fun B => count s (signed u B) 0) _
      (fun B _ => (count_law (signed_inj hi B) hl s).bound 0)
    rwa [card_powersetCard,nsmul_eq_mul] at hle
  · rw [ite_eq_right h,zero_mul]
    apply le_of_eq
    refine sum_eq_zero fun B hb => sum_eq_zero fun z _ => ite_eq_right ?_
    intro he
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp hb
    exact h (h2 ▸ total_mod (z:=z) hu h1 he.symm)

theorem reduced {u : α → Fin L → ℤ} (hu : Good u) (hm : ∀ i x, u i x%3≠0)
    (hl : 0<L) (s : Finset α) :
    sym s u 0 ≤ third s.card * ((L:ℤ)^(Fintype.card α-s.card) * peak s.card L) := by
  rw [unit_sym]
  exact mod_sym (fun i x => unit_mod (hm i x)) (fun i => unit_inj (hu.inj i) (hu.pos i)) hl s

end ChainCount

#print axioms ChainCount.total_mod
#print axioms ChainCount.mod_sym
#print axioms ChainCount.reduced
