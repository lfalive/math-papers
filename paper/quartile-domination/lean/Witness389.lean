import Split389

open Finset
namespace WoW389
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

structure Witness (K : Finset X) (D P : Finset Y) (N : X → Finset Y) : Prop where
  sub : D ⊆ P
  size : K.card = D.card + 1
  hit : ∀ x ∈ K, 2 ≤ (N x ∩ D).card
  minimal : ∀ Q ⊆ P, Q.card < D.card → (covered K N Q).card ≤ Q.card
  maximal : ∀ Q ⊆ P, Q.card = D.card → (∀ x ∈ K, 2 ≤ (N x ∩ Q).card) →
    volume K Q N ≤ volume K D N

omit [DecidableEq X] in
theorem choose_witness (R : Finset X) (P : Finset Y) (N : X → Finset Y)
    (h : ∃ D ⊆ P, D.card < (covered R N D).card) :
    ∃ K ⊆ R, ∃ D, Witness K D P N := by
  obtain ⟨D₀,hs,he⟩ := h
  let F := P.powerset.filter fun D => D.card < (covered R N D).card
  obtain ⟨D,hD,hm⟩ := exists_min_image F Finset.card
    ⟨D₀,mem_filter.mpr ⟨mem_powerset.mpr hs,he⟩⟩
  obtain ⟨hb,hk⟩ := mem_filter.mp hD
  obtain ⟨K,hK,hc⟩ := exists_subset_card_eq (show D.card+1 ≤ (covered R N D).card from hk)
  have hr : K ⊆ R := hK.trans (filter_subset _ _)
  let W := P.powerset.filter fun U => U.card = D.card ∧ ∀ x ∈ K, 2 ≤ (N x ∩ U).card
  have hW : D ∈ W := mem_filter.mpr ⟨hb,rfl,fun x hx => (mem_filter.mp (hK hx)).2⟩
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image W (fun U => volume K U N) ⟨_,hW⟩
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hQ
  refine ⟨K,hr,Q,mem_powerset.mp h1,hc.trans (by rw [h2]),h3,?_,?_⟩
  · intro V hs' hv
    by_contra! h'
    have hz := lt_of_lt_of_le h' (card_le_card (filter_subset_filter _ hr))
    have := hm V (mem_filter.mpr ⟨mem_powerset.mpr hs',hz⟩)
    omega
  · intro V hs' hv he'
    exact hmax V (mem_filter.mpr ⟨mem_powerset.mpr hs',hv.trans h2,he'⟩)

variable {K : Finset X} {D P : Finset Y} {N E : X → Finset Y}

theorem Witness.frame (w : Witness K D P N) :
    ∃ E : X → Finset Y, Frame K D E ∧ ∀ x ∈ K, E x ⊆ N x := by
  have h : ∀ x, ∃ Z : Finset Y, x ∈ K → Z ⊆ N x ∩ D ∧ Z.card = 2 := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨Z,h1,h2⟩ := exists_subset_card_eq (w.hit x hx)
      exact ⟨Z,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨∅,by simp [hx]⟩
  choose E he using h
  exact ⟨E,⟨fun x hx => (he x hx).2,fun x hx => (he x hx).1.trans inter_subset_right⟩,
    fun x hx => (he x hx).1.trans inter_subset_left⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem Frame.restrict (fr : Frame K D E) {L : Finset X} (h : L ⊆ K) : Frame L D E :=
  ⟨fun x hx => fr.pair x (h hx),fun x hx => fr.inside x (h hx)⟩

omit [DecidableEq X] in
theorem rows_hit (fr : Frame K D E) (inc : ∀ x ∈ K, E x ⊆ N x)
    (A : Finset Y) : rows K E A ⊆ covered K N A := by
  intro x hx
  obtain ⟨h,k⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,(fr.pair x h) ▸ card_le_card (subset_inter (inc x h) k)⟩

omit [DecidableEq X] in
theorem pair_hit {x : X} {a b : Y} {U : Finset Y}
    (ha : a ∈ N x) (hb : b ∈ N x) (haa : a ∈ U) (hbb : b ∈ U) (hne : a ≠ b) :
    2 ≤ (N x ∩ U).card := by
  have hz : ({a,b} : Finset Y) ⊆ N x ∩ U := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact mem_inter.mpr ⟨ha,haa⟩
    · exact mem_inter.mpr ⟨hb,hbb⟩
  simpa only [card_pair hne] using card_le_card hz

omit [DecidableEq X] in
theorem Witness.bound_rows (w : Witness K D P N) (fr : Frame K D E)
    (inc : ∀ x ∈ K, E x ⊆ N x) {U : Finset Y} (hs : U ⊆ D)
    (ht : U.card < D.card) : (rows K E U).card ≤ U.card :=
  (card_le_card (rows_hit fr inc _)).trans (w.minimal _ (hs.trans w.sub) ht)

omit [DecidableEq X] in
theorem Witness.replace (w : Witness K D P N) {b c : Y}
    (hb : b ∈ P) (hbd : b ∉ D) (hc : c ∈ D)
    (hh : ∀ x ∈ K, 2 ≤ (N x ∩ insert b (D.erase c)).card) :
    (meet K N b).card ≤ (meet K N c).card := by
  have hsub : insert b (D.erase c) ⊆ P := insert_subset hb ((erase_subset _ _).trans w.sub)
  have hn : b ∉ D.erase c := fun h => hbd (mem_erase.mp h).2
  have hh' := w.maximal _ hsub (by
    rw [card_insert_of_notMem hn,card_erase_of_mem hc]
    have := card_pos.mpr (show D.Nonempty from ⟨c,hc⟩)
    omega) hh
  rw [flip_volume,flip_volume,sum_insert hn] at hh'
  have h1 := add_sum_erase D (fun u => (meet K N u).card) hc
  unfold meet at *
  omega

end WoW389
