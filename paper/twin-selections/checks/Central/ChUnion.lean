import ChCollision

open Finset
namespace ChainCount

def live (j : ℕ) : Prop := 0 < j ∧ j%2 = 0

instance (j : ℕ) : Decidable (live j) := by unfold live; infer_instance

def budget (n L : ℕ) (v : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range (n+1), if live j then
    (n.choose j:ℤ) * ((L:ℤ)^(n-j) * v j) else 0

variable {α : Type} [DecidableEq α] {L : ℕ}

def bad (u v : α → Fin L → ℤ) (z : α → Fin L) (s : Finset α) : ℤ :=
  if live s.card then hit u z s + hit v z s else 0

theorem bad_nonneg (u v : α → Fin L → ℤ) (z : α → Fin L) (s : Finset α) :
    0 ≤ bad u v z s := by
  unfold bad
  split
  · exact add_nonneg (hit_nonneg ..) (hit_nonneg ..)
  · exact le_rfl

variable [Fintype α]

theorem all_bad {u v : α → Fin L → ℤ} (hu : ∀ i x, u i x % 2 = 1)
    (hv : ∀ i x, v i x % 2 = 1) (z : α → Fin L)
    (hz : ¬ (Reads (fun i => u i (z i)) ∧ Reads (fun i => v i (z i)))) :
    2 ≤ ∑ s ∈ (univ : Finset α).powerset, bad u v z s := by
  have le (s : Finset α) : bad u v z s ≤ ∑ t ∈ (univ : Finset α).powerset, bad u v z t :=
    single_le_sum (f:=bad u v z) (fun t _ => bad_nonneg ..) (mem_powerset.mpr (subset_univ s))
  by_cases he : Reads (fun i => u i (z i))
  · obtain ⟨s,h1,h2,h3⟩ := collision hv z (fun h => hz ⟨he,h⟩)
    exact le_trans (by
      rw [bad,ite_eq_left (show live s.card from ⟨h1,h2⟩)]
      exact h3.trans (le_add_of_nonneg_left (hit_nonneg ..))) (le s)
  · obtain ⟨s,h1,h2,h3⟩ := collision hu z he
    exact le_trans (by
      rw [bad,ite_eq_left (show live s.card from ⟨h1,h2⟩)]
      exact h3.trans (le_add_of_nonneg_right (hit_nonneg ..))) (le s)

theorem cost_le {u v : α → Fin L → ℤ} {c : ℕ → ℤ}
    (hc : ∀ s : Finset α, live s.card → sym s u 0 + sym s v 0 ≤
        (L:ℤ)^(Fintype.card α-s.card) * c s.card) :
    ∑ z, ∑ s ∈ (univ : Finset α).powerset, bad u v z s ≤ budget (Fintype.card α) L c := by
  rw [sum_comm,sum_powerset,card_univ]
  unfold budget
  refine sum_le_sum fun j _ => ?_
  let b := if live j then (L:ℤ)^(Fintype.card α-j) * c j else 0
  have h : ∀ s ∈ powersetCard j (univ : Finset α), ∑ z, bad u v z s ≤ b := by
    intro s hs
    have e := (mem_powersetCard.mp hs).2
    subst j
    by_cases he : live s.card
    · simp only [bad,b,ite_eq_left he,sum_add_distrib,sum_hit]
      exact hc s he
    · simp [bad,b,he]
  have hh := (powersetCard j (univ : Finset α)).sum_le_card_nsmul _ b h
  rw [nsmul_eq_mul,card_powersetCard,card_univ] at hh
  simpa [b,mul_ite] using hh

theorem avoid {u v : α → Fin L → ℤ} {c : ℕ → ℤ}
    (hu : ∀ i x, u i x % 2 = 1) (hv : ∀ i x, v i x % 2 = 1)
    (hc : ∀ s : Finset α, live s.card → sym s u 0 + sym s v 0 ≤
        (L:ℤ)^(Fintype.card α-s.card) * c s.card)
    (hsmall : budget (Fintype.card α) L c < (L:ℤ)^Fintype.card α * 2) :
    ∃ z : α → Fin L, Reads (fun i => u i (z i)) ∧ Reads (fun i => v i (z i)) := by
  by_contra! h
  have hbad : ∀ z : α → Fin L, 2 ≤ ∑ s ∈ (univ : Finset α).powerset, bad u v z s :=
    fun z => all_bad hu hv z (fun hz => h z hz.1 hz.2)
  have hle := (sum_le_sum (s:=univ) (fun z _ => hbad z)).trans (cost_le hc)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at hle
  exact (not_lt_of_ge hle) hsmall

end ChainCount

#print axioms ChainCount.bad_nonneg
#print axioms ChainCount.all_bad
#print axioms ChainCount.cost_le
#print axioms ChainCount.avoid
