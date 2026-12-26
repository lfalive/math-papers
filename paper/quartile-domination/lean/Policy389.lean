import Tags389

/-! Soundness of the priority rule used by the integer recurrence. -/
open Finset
namespace WoW389.Lottery.DP
noncomputable section
variable {V : Type} [DecidableEq V] {H : Net V} {A : Finset V} {b : V → ℕ}
  {x : V} {w : Rates} {a n z : ℕ}

theorem choose_next (hs : simple H) (hf : fit H A b) (ha : A.card ≤ 11)
    (hx : x ∈ A) (hm : ∀ v ∈ A, code H A b x ≤ code H A b v)
    (hc : check w a n (emit A (code H A b)) z = true) :
    next w a n z (b x)
      (emit (A.erase x) (code H (A.erase x) b))
      (emit (A.erase x) (code H (A.erase x) (addAt b (nbr H x)))) = true := by
  let t := code H A b
  have ho := tag_ok (hf x hx)
  have hp := emit_pos A t ⟨x,hx⟩
  have hl : first (emit A t) = t x := first_min ha hx hm ho.1
  have hb : damp (t x) = b x := ho.2.1
  have h1 : t x ≤ 1 ↔ (nbr H x ∩ A).card = 1 := ho.2.2.1
  have h2 : t x = 2 ↔ (nbr H x ∩ A).card = 2 := ho.2.2.2.1
  have h3 : 3 ≤ t x ↔ (nbr H x ∩ A).card = 0 := ho.2.2.2.2
  change check w a n (emit A t) z = true at hc
  rw [check,ite_eq_right hp.ne'] at hc
  change (if first (emit A t) ≤ 1 then _ else _) = true at hc
  rw [hl,hb] at hc
  have hd := arise hs hx
  by_cases h : t x ≤ 1
  · rw [ite_eq_left h,← erase_code t hx] at hc
    have h4 := h1.mp h
    obtain ⟨u,hu⟩ := card_eq_one.mp h4
    have h5 : u ∈ nbr H x ∩ A := by simp [hu]
    have h6 : t u ≤ 2 := ((code_change hf hx (hd h5)).1 (mem_inter.mp h5).1).1
    have h7 : digit (emit (A.erase x) t) (t u) ≠ 0 := by
      rw [occupancy _ _ ((card_le_card (erase_subset _ _)).trans ha)]
      apply Nat.ne_of_gt
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hd h5,rfl⟩⟩
    have hz := Pri.Arith.all_ok hc (t u) (by omega)
    rw [leaf,Bool.or_eq_true,beq_iff_eq] at hz
    obtain ⟨e1,e2⟩ := local_codes hs hf hx (t u) (by
      intro v hv; rw [hu,mem_singleton] at hv; subst v; rfl)
    rw [e1,e2,h4,one_mul,one_mul,one_mul]
    exact hz.resolve_left h7
  rw [ite_eq_right h] at hc
  by_cases he : t x = 2
  · rw [ite_eq_left he,Bool.or_eq_true,decide_eq_true_eq] at hc
    have hd2 := h2.mp he
    have hy : ∀ u ∈ nbr H x ∩ A, t u = 2 := by
      intro u hu
      have hz : t u ≤ 2 := ((code_change hf hx (hd hu)).1 (mem_inter.mp hu).1).1
      exact le_antisymm hz (he ▸ hm u (mem_inter.mp hu).2)
    have hi : insert x (nbr H x ∩ A) ⊆ A.filter (fun z => t z = 2) := by
      apply insert_subset (mem_filter.mpr ⟨hx,he⟩)
      exact fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2,hy u hu⟩
    have hf' : ¬digit (emit A t) 2 < 3 := by
      rw [occupancy _ _ ha]
      have hg := card_le_card hi
      rw [card_insert_of_notMem (by simp [hs.self x]),hd2] at hg
      omega
    obtain ⟨e1,e2⟩ := local_codes hs hf hx 2 hy
    rw [e1,e2,hd2,erase_code _ hx]
    change next _ _ _ _ _
      (emit A t - token (t x) - 2*token 2 + 2*token (bare 2))
      (emit A t - token (t x) - 2*token 2 + 2*token (tilted 2)) = true
    rw [he,show emit A t - token 2 - 2*token 2 = emit A t - 3*token 2 by omega]
    exact hc.resolve_left hf'
  · rw [ite_eq_right he,← erase_code t hx] at hc
    have h4 := h3.mp (by omega)
    obtain ⟨e1,e2⟩ := local_codes hs hf hx 0 (by rw [card_eq_zero.mp h4]; simp)
    rw [e1,e2,h4,zero_mul,zero_mul,zero_mul,add_zero,Nat.sub_zero]
    exact hc

#print axioms choose_next
end
end WoW389.Lottery.DP
