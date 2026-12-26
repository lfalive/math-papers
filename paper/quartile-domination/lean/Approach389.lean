import RowFit389

/-! The remaining finite case for quartile four. -/
open Finset SimpleGraph
namespace WoW389.Probe
open Pri.Arith Shape WoW389.Probe.Frame

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem forced_choice (hc : G.Connected) (hn : 2 < Fintype.card V) (hm : mult G = 2) :
    ∃ F ⊆ low G, F.card = min (low G).card 2 ∧ ∀ x, x ∉ F → 2 ≤ G.degree x := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let L := univ.filter (fun x => G.degree x=1)
  have hl : L ⊆ low G := fun x hx =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.le.trans (by decide)⟩
  have ht : L.card ≤ min (low G).card 2 :=
    le_min (card_le_card hl) ((freq_le G 1).trans hm.le)
  obtain ⟨F,h1,h2,h3⟩ := exists_subsuperset_card_eq hl ht (min_le_left _ _)
  refine ⟨F,h2,h3,fun x hx => ?_⟩
  have := hc.preconnected.degree_pos_of_nontrivial x
  by_contra! hh
  exact hx (h1 (mem_filter.mpr ⟨mem_univ _,by omega⟩))

theorem pick_roots (hn : 2 < Fintype.card V) (hm : mult G = 2) (hq : quart G = 4)
    (hh : 14+4*(low G).card < Fintype.card V) :
    ∃ y : ℕ → V, Set.InjOn y (range 3) ∧ ∀ j, j<3 → G.degree (y j) = rootD j := by
  let T := univ.filter fun x => G.degree x=3
  let D := univ.filter fun x => G.degree x=4
  have hv := quart_count G hn
  rw [hq] at hv
  have sub : (univ.filter fun v => G.degree v ≤ 4) ⊆ low G ∪ (T ∪ D) := by
    intro v hv
    have := (mem_filter.mp hv).2
    simp only [T,D,low,mem_union,mem_filter,mem_univ,true_and]
    omega
  have hh' := (hv.trans (card_le_card sub)).trans (card_union_le _ _)
  have := card_union_le T D
  have ht : T.card ≤ 2 := (freq_le G 3).trans hm.le
  have hd : D.card ≤ 2 := (freq_le G 4).trans hm.le
  obtain ⟨a,b,hab,hD⟩ := card_eq_two.mp (show D.card=2 by omega)
  have ha : G.degree a=4 := (mem_filter.mp (show a∈D from by rw [hD]; simp)).2
  have hb : G.degree b=4 := (mem_filter.mp (show b∈D from by rw [hD]; simp)).2
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<T.card by omega)
  have hg : G.degree c=3 := (mem_filter.mp hc).2
  have hac : a≠c := fun h => by rw [h,hg] at ha; omega
  have hbc : b≠c := fun h => by rw [h,hg] at hb; omega
  refine ⟨fun j => if j=0 then a else if j=1 then b else c,?_,?_⟩
  · intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    obtain rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 := by omega
    all_goals obtain rfl|rfl|rfl : j=0 ∨ j=1 ∨ j=2 := by omega
    all_goals simp [hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc] at hij ⊢
  intro j hj
  obtain rfl|rfl|rfl : j=0 ∨ j=1 ∨ j=2 := by omega
  all_goals simp [rootD,ha,hb,hg]

omit [DecidableEq V] in
theorem ranked {F : Finset V} (hf : F ⊆ low G) (hs : F.card = min (low G).card 2)
    (hl : ∀ x, x ∉ F → 2 ≤ G.degree x) (hm : mult G = 2) {y : ℕ → V}
    (hi : Set.InjOn y (range 3)) (hy : ∀ j, j<3 → G.degree (y j)=rootD j) {r : ℕ}
    (hr : r=2 ∨ r=3) : Ready G ⟨F,y,r⟩ := by
  have ht : r≤3 := by omega
  refine ⟨Or.inr hr,hm,hf,hl,hs,hi.mono ?_,fun j hj => hy j (lt_of_lt_of_le hj ht)⟩
  exact range_mono ht

theorem grant {E : Frame V} {s : Shape}
    (he : Ready G E) (hs : Fit G E s) (ht : seen s = true) :
    gamma G < 8+2*(low G).card := by
  obtain ⟨t,c,h1,h2⟩ := access hs ht
  exact sufficient he h1 h2

omit [DecidableEq V] in
theorem cnt_bound {E : Frame V} (he : Ready G E) (v : V) :
    cnt G v E.force ≤ min (low G).card 2 := by
  rw [← he.amount]
  exact card_filter_le _ _

theorem case_three {E : Frame V} (he : Ready G E) (hr : E.r=3)
    (hu : cnt G (E.y 0) E.force = 0) (hv : cnt G (E.y 1) E.force = 0)
    (ht : let n := Fintype.card V
          let a := (low G).card
          let e := edge G (E.y 0) (E.y 1)
          let w := shared G E.force (E.y 0) (E.y 1)
          allBelow (fun p => allBelow (fun q => allBelow (fun x => allBelow (fun y =>
            allBelow (fun z => allBelow (checkTriple n a e w p q x y z) 3) 4) 4) 4) 2) 2 = true) :
    gamma G < 8+2*(low G).card := by
  apply grant he (trio_fit he hr hu hv)
  have hh := roots_three he hr hu hv
  dsimp only at hh ht
  have hz := cnt_bound he (E.y 2)
  have hp := edge_le G (E.y 0) (E.y 2)
  have hq := edge_le G (E.y 1) (E.y 2)
  have h1 := all_ok ht (edge G (E.y 0) (E.y 2)) (by omega)
  have h2 := all_ok h1 (edge G (E.y 1) (E.y 2)) (by omega)
  have h3 := all_ok h2 ((E.tiles G).size 5) (by omega)
  have h4 := all_ok h3 ((E.tiles G).size 6) (by omega)
  have h5 := all_ok h4 ((E.tiles G).size 7) (by omega)
  have h6 := all_ok h5 (cnt G (E.y 2) E.force) (by omega)
  rw [checkTriple,ite_eq_left (by omega)] at h6
  exact h6

theorem case_pair {F : Finset V} (hf : F ⊆ low G) (hs : F.card = min (low G).card 2)
    (hl : ∀ x, x ∉ F → 2 ≤ G.degree x) (hm : mult G = 2) {y : ℕ → V}
    (hi : Set.InjOn y (range 3)) (hy : ∀ j, j<3 → G.degree (y j)=rootD j)
    (ht : let n := Fintype.card V
          let a := (low G).card
          allBelow (fun e => allBelow (fun w => allBelow (fun u =>
            allBelow (checkPair n a e w u) 3) 3) 5) 2 = true) :
    gamma G < 8+2*(low G).card := by
  have hr := ranked hf hs hl hm hi hy (Or.inl rfl)
  have h3 := ranked hf hs hl hm hi hy (Or.inr rfl)
  have hh := roots_two hr rfl
  have he := edge_le G (y 0) (y 1)
  have hu := cnt_bound hr (y 0)
  have hv := cnt_bound hr (y 1)
  dsimp only at hh hu hv ht
  have h1 := all_ok ht (edge G (y 0) (y 1)) (by omega)
  have h2 := all_ok h1 (shared G F (y 0) (y 1)) (by omega)
  have h4 := all_ok h2 (cnt G (y 0) F) (by omega)
  have h5 := all_ok h4 (cnt G (y 1) F) (by omega)
  rw [checkPair] at h5
  split at h5
  next ht => exact case_three h3 rfl ht.1 ht.2.1 h5
  next =>
    rw [ite_eq_left (by omega)] at h5
    exact grant hr (pair_fit hr rfl) h5

theorem two_low (hc : G.Connected) (hn : 2 < Fintype.card V) (hm : mult G = 2)
    (hq : quart G = 4) (ha : 1 ≤ (low G).card) :
    gamma G < 8+2*(low G).card := by
  have hg := twice_gamma G
  have hd := low_le G hc hn
  have hu := quart_range G hn
  rw [hm] at hd
  rw [hm,hq] at hu
  have ht := levels (n := Fintype.card V) ha (by omega) (by omega)
  by_cases he : 16+3*(low G).card ≤ Fintype.card V
  · rw [checkLevel,ite_eq_left (by omega)] at ht
    obtain ⟨F,hf,hs,hl⟩ := forced_choice hc hn hm
    split at ht
    next =>
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hr : Ready G ⟨F,fun _ => v,0⟩ :=
        ⟨Or.inl rfl,hm,hf,hl,hs,by simp,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      exact grant hr (blank_fit hr rfl) ht
    next hh =>
      obtain ⟨y,hi,hy⟩ := pick_roots hn hm hq (by omega)
      exact case_pair hf hs hl hm hi hy ht
  omega

#print axioms case_three
#print axioms case_pair
#print axioms two_low
end WoW389.Probe
