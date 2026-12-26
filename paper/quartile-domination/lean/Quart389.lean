import Cut389
open Finset SimpleGraph
namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem freq_le (d : ℕ) : freq G d ≤ mult G := by
  by_cases h : ∃ v, G.degree v = d
  · obtain ⟨v,rfl⟩ := h
    exact le_sup (f := fun x => freq G (G.degree x)) (mem_univ v)
  · push Not at h
    simp [freq,h]

omit [DecidableEq V] in
theorem mult_ge (hc : G.Connected) (hn : 2 < Fintype.card V) : 2 ≤ mult G := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h : ∀ v ∈ univ, G.degree v ∈ Icc 1 (Fintype.card V - 1) := by
    intro v _
    have h1 := hc.preconnected.degree_pos_of_nontrivial v
    have h2 := degree_lt_card_verts (G := G) v
    rw [mem_Icc]
    omega
  obtain ⟨d,_,hd⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := 1) h
    (by rw [Nat.card_Icc,card_univ]; omega)
  exact le_trans (show 2 ≤ freq G d from hd) (freq_le G d)

omit [DecidableEq V] in
theorem quart_count (hn : 2 < Fintype.card V) :
    (Fintype.card V + 3) / 4 ≤ (univ.filter fun v => G.degree v ≤ quart G).card := by
  let i := (Fintype.card V + 3) / 4
  let l := degrees G
  have len : l.length = Fintype.card V := by simp [l,degrees]
  have hi : 0 < i := by unfold i; omega
  have hil : i ≤ l.length := by unfold i; omega
  have idx : i - 1 < l.length := by omega
  have q : quart G = l[i-1] := by
    change l.getD (i-1) 0 = _
    rw [List.getD,List.getElem?_eq_getElem idx]; rfl
  have pairs : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have filt : (l.take i).filter (fun a => decide (a ≤ quart G)) = l.take i := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
    rw [decide_eq_true_eq,q,List.get_eq_getElem,List.getElem_take]
    have hj := j.isLt
    have hjlen : (l.take i).length = i := by simp [List.length_take,hil]
    by_cases he : j.val = i - 1
    · simp [he]
    · exact pairs.rel_get_of_lt (a := ⟨j.val,by omega⟩) (b := ⟨i-1,idx⟩)
        (show j.val < i - 1 by omega)
  have hc : (↑(l.take i) : Multiset ℕ) ≤ ↑l :=
    Multiset.coe_le.mpr (List.take_sublist i l).subperm
  have z := Multiset.card_le_card (Multiset.filter_le_filter (· ≤ quart G) hc)
  rw [Multiset.filter_coe,filt,Multiset.coe_card,List.length_take,min_eq_left hil] at z
  change i ≤ _
  unfold l degrees at z
  rw [Multiset.sort_eq,Multiset.filter_map,Multiset.card_map] at z
  exact z

theorem degree_range (q : ℕ) :
    (univ.filter fun v => G.degree v ≤ q).card ≤ (low G).card + (q-2)*mult G := by
  let F := fun d => (univ : Finset V).filter fun v => G.degree v = d
  have h : (univ.filter fun v => G.degree v ≤ q) ⊆
      low G ∪ (Icc 3 q).biUnion F := by
    intro v hv
    obtain ⟨_,hv⟩ := mem_filter.mp hv
    by_cases h2 : G.degree v ≤ 2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h2⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨G.degree v,mem_Icc.mpr ⟨by omega,hv⟩,
          mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have b : ((Icc 3 q).biUnion F).card ≤ (q-2)*mult G := by
    refine le_trans card_biUnion_le ?_
    calc
      _ ≤ ∑ _d ∈ Icc 3 q, mult G := sum_le_sum fun d _ => freq_le G d
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc]; congr 1
  exact le_trans (card_le_card h) ((card_union_le _ _).trans (Nat.add_le_add_left b _))

theorem quart_range (hn : 2 < Fintype.card V) :
    Fintype.card V ≤ 4*((low G).card + (quart G-2)*mult G) := by
  have := (quart_count G hn).trans (degree_range G (quart G))
  omega

theorem low_le (hc : G.Connected) (hn : 2 < Fintype.card V) :
    (low G).card ≤ 2 * mult G := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let F := fun d => (univ : Finset V).filter fun v => G.degree v = d
  have sub : low G ⊆ F 1 ∪ F 2 := by
    intro x hx
    have := hc.preconnected.degree_pos_of_nontrivial x
    have := (mem_filter.mp hx).2
    simp only [F,mem_union,mem_filter,mem_univ,true_and]
    omega
  have z := (card_le_card sub).trans (card_union_le _ _)
  change _ ≤ freq G 1 + freq G 2 at z
  have := freq_le G 1
  have := freq_le G 2
  omega
end WoW389
#print axioms WoW389.quart_range
#print axioms WoW389.mult_ge
#print axioms WoW389.low_le
