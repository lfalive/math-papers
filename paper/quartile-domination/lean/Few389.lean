import Switch389
open Finset SimpleGraph
namespace WoW389.Route
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A U T : Finset V} {n : ℕ} {f : ℕ → V}

theorem same_one (hd : ∀ b ∈ Aᶜ, 3 ≤ cnt G b A) (hg : A.card ≤ gamma G) {x : V}
    (hx : x ∈ A) : cnt G x A ≤ 1 := by
  by_contra! hn
  have hh : dominates G (A.erase x) := by
    intro y hy
    have he := cnt_sdiff G (show {x} ⊆ A from singleton_subset_iff.mpr hx) y
    rw [sdiff_singleton_eq_erase] at he
    by_cases e : y = x
    · subst y
      have hm : cnt G x {x} = 0 := by simp [cnt]
      omega
    · have ha : y ∉ A := fun h => hy (mem_erase.mpr ⟨e,h⟩)
      have := hd y (mem_compl.mpr ha)
      have hl : cnt G y {x} ≤ 1 := by
        exact (card_le_card (filter_subset _ _)).trans (card_singleton x).le
      omega
  exact not_lt.mpr (hg.trans (bound G hh)) (card_erase_lt_of_mem hx)

omit [Fintype V] [DecidableRel G.Adj] in
theorem fed_pair {x y : V} (h : G.Adj x y) : Fed G {x,y} := by
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact ⟨y,by simp,h⟩
  · exact ⟨x,by simp,h.symm⟩

theorem few (hc : Joined G A) (h : Thin G A) (hd : ∀ b ∈ Aᶜ, 3 ≤ cnt G b A)
    (hg : A.card ≤ gamma G) : edges G A A ≤ 2 := by
  by_cases he : ∃ x ∈ A, ∃ y ∈ A, G.Adj x y
  · obtain ⟨x,hx,y,hy,hxy⟩ := he
    have hm : ∀ u ∈ A, u ∉ ({x,y} : Finset V) → cnt G u A = 0 := by
      intro u hu hu'
      by_contra hn
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (A.filter (G.Adj u)).card from Nat.pos_of_ne_zero hn)
      obtain ⟨hv,huv⟩ := mem_filter.mp hv
      have ux : u ≠ x := fun e => hu' (e.symm ▸ mem_insert_self _ _)
      have uy : u ≠ y := fun e => hu' (by simp [e])
      have vx : v ≠ x := by
        rintro rfl
        have := via_two hu hy uy huv.symm hxy
        have := same_one hd hg hx
        omega
      have vy : v ≠ y := by
        rintro rfl
        have := via_two hu hx ux huv.symm hxy.symm
        have := same_one hd hg hy
        omega
      have dis : Disjoint ({x,y} : Finset V) {u,v} := by
        simp [ux,uy,vx,vy]
      exact not_lt.mpr hg (switch hc h hd (insert_subset hx (singleton_subset_iff.mpr hy))
        (by simp) (fed_pair hxy) (insert_subset hu (singleton_subset_iff.mpr hv))
        (by simp) (fed_pair huv) dis)
    unfold edges
    rw [← sum_subset (show ({x,y} : Finset V) ⊆ A from
      insert_subset hx (singleton_subset_iff.mpr hy)) hm]
    rw [sum_insert (by simp [hxy.ne] : x ∉ ({y} : Finset V)),sum_singleton]
    exact Nat.add_le_add (same_one hd hg hx) (same_one hd hg hy)
  · push Not at he
    have hh : ∀ x ∈ A, cnt G x A = 0 := fun x hx =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr (he x hx))
    rw [edges,sum_eq_zero hh]
    decide

structure Nice (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop where
  joins : Joined G A
  thin : Thin G A
  many : ∀ b ∈ Aᶜ, 3 ≤ cnt G b A

theorem complement_bound (h : Nice G A) : gamma G ≤ A.card :=
  bound G (show dominates G A from fun v hv => le_trans (by decide) (h.many v (mem_compl.mpr hv)))

theorem spread_bound (h : Nice G A) (h' : Nice G Aᶜ) (he : 2*gamma G = Fintype.card V) :
    (∑ v, G.degree v) ≤ 2*cut G A + 4 := by
  have h1 := complement_bound h
  have h2 := complement_bound h'
  have := card_compl_add_card A
  have ha := few h.joins h.thin h.many (by omega)
  have hb := few h'.joins h'.thin h'.many (by omega)
  have hc := sum_add_sum_compl A (fun v => G.degree v)
  have eq : ∀ S : Finset V, edges G S S + cut G S = ∑ v ∈ S, G.degree v := by
    intro S
    rw [cut,edges,edges,← sum_add_distrib]
    exact sum_congr rfl fun v _ => cnt_sum G v S
  have h3 := eq A
  have h4 := eq Aᶜ
  rw [cut_compl] at h4
  omega

theorem nice_cut (hn : 2 < Fintype.card V) (hq : quart G = 4)
    (hm : 5 ≤ mult G) (h : Nice G A) (h' : Nice G Aᶜ) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  apply Nat.lt_of_not_ge
  intro hf
  obtain ⟨_,hc,hg,_⟩ := tight4 G hn hq (by omega) hf
  have := spread_bound h h' (by omega)
  have := near_obstruction G hn hq (by omega) hf A
  omega
end WoW389.Route
#print axioms WoW389.Route.nice_cut
