import Exception389

/-! Deterministic deletion. A witness of maximum label in a closed
neighbourhood accounts for all later effects of removing several seeds. -/
open Finset SimpleGraph
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem near_dichotomy {t : ℕ} {u a v : V} {x : World V}
    (he : eligible G t u a x) (hadj : G.Adj v u) (hd : 3 ≤ G.degree v) :
    passes G t u v x ∨ v = a ∧ hits 574 ((G.neighborFinset v).erase u) x = 0 := by
  by_cases h : v = a
  · subst v
    exact he.2.imp_right (fun hz => ⟨rfl,hz⟩)
  · exact Or.inl (he.1.2 _ (mem_erase.mpr ⟨h,mem_filter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,hd⟩⟩))

theorem zero_others {v u : V} {x : World V}
    (hz : hits 574 ((G.neighborFinset v).erase u) x = 0) :
    cnt G v (seed 574 x) ≤ 1 ∧
      (u ∉ seed 574 x → cnt G v (seed 574 x) = 0) := by
  have sub : (seed 574 x).filter (G.Adj v) ⊆ {u} := by
    intro y hy
    obtain ⟨hs,ha⟩ := mem_filter.mp hy
    rw [mem_singleton]
    by_contra h
    exact Nat.ne_of_gt (card_pos.mpr ⟨y,mem_filter.mpr
      ⟨mem_erase.mpr ⟨h,(G.mem_neighborFinset _ _).mpr ha⟩,(mem_filter.mp hs).2⟩⟩) hz
  refine ⟨(card_le_card sub).trans (card_singleton _).le,?_⟩
  intro hu
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun y hy => hu (mem_singleton.mp (sub hy) ▸ (mem_filter.mp hy).1)

theorem own_two {t : ℕ} {u a : V} {x : World V}
    (he : eligible G t u a x) (hd : 3 ≤ G.degree u) :
    2 ≤ cnt G u (seed t x) := by
  rw [cnt_seed]
  exact he.1.1.resolve_left (by omega)

theorem passed_two {t : ℕ} {u v : V} {x : World V}
    (he : passes G t u v x) (hv : v ∉ seed t x) :
    2 ≤ cnt G v (seed t x) := by
  rw [cnt_seed]
  exact (he.resolve_left (fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))).trans
    (card_le_card (filter_subset_filter _ (erase_subset _ _)))

def free (a : V → V) (x : World V) :=
  univ.filter fun u => u ∉ seed 574 x ∧ eligible G 574 u (a u) x

theorem free_count (a : V → V) (x : World V) :
    (pool G (seed 574 x)).card + (free G a x).card + (seed 574 x).card ≤ Fintype.card V := by
  have hs : free G a x ⊆ (seed 574 x)ᶜ := fun _ h => mem_compl.mpr (mem_filter.mp h).2.1
  have hd : Disjoint (pool G (seed 574 x)) (free G a x) := by
    refine disjoint_left.mpr fun u hu hf => ?_
    obtain ⟨hn,he⟩ := (mem_filter.mp hf).2
    rcases mem_union.mp hu with hw | h
    · obtain ⟨_,h3,h0,_⟩ := mem_filter.mp hw
      have := own_two G he h3
      omega
    obtain ⟨v,hv,ho⟩ := mem_biUnion.mp h
    obtain ⟨_,h3,h1,hnv⟩ := mem_filter.mp hv
    rcases mem_insert.mp ho with rfl | ho
    · have := own_two G he h3
      omega
    have hadj := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp ho).1
    rcases near_dichotomy G he hadj h3 with hpas | ⟨_,hz⟩
    · have := passed_two G hpas hnv
      omega
    · have := (zero_others G hz).2 hn
      omega
  rw [← card_union_of_disjoint hd]
  have := card_le_card (union_subset (Batch.pool_sub G _) hs)
  have := card_compl_add_card (seed 574 x)
  omega

def remove (a : V → V) (x : World V) :=
  univ.filter fun u => u ∈ seed 574 x ∧ (x u).val < 630 ∧
    eligible G ((x u).val+1) u (a u) x

def debit (a : V → V) (x : World V) :=
  (remove G a x).filter fun u => ¬ passes G ((x u).val+1) u (a u) x

def forced (a : V → V) (x : World V) :=
  oneRows G (seed 574 x) ∩ (debit G a x).image a

theorem initial (a : V → V) (x : World V) : remove G a x ⊆ seed 574 x :=
  fun _ hu => (mem_filter.mp hu).2.1

omit [DecidableEq V] in
theorem seed_sub (x : World V) {p t : ℕ} (h : p ≤ t) : seed t x ⊆ seed p x :=
  fun _ hu => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hu).2⟩

theorem local_loss (a : V → V) (x : World V) {v : V} (hd : 3 ≤ G.degree v)
    (hv : v ∉ seed 574 x \ remove G a x)
    (h0 : v ∈ seed 574 x ∨ 1 ≤ cnt G v (seed 574 x))
    (h1 : cnt G v (seed 574 x \ remove G a x) < 2)
    (h2 : cnt G v (seed 574 x \ remove G a x) < cnt G v (seed 574 x) ∨ v ∈ seed 574 x) :
    v ∈ forced G a x := by
  let S := seed 574 x
  let X := remove G a x
  let H := X ∩ insert v (G.neighborFinset v)
  have hn : H.Nonempty := by
    rcases h2 with hl | hs
    · by_contra he
      apply Nat.not_le_of_lt hl
      refine card_le_card fun y hy => ?_
      obtain ⟨hs,hadj⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,fun hx => he ⟨y,mem_inter.mpr
        ⟨hx,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj)⟩⟩⟩,hadj⟩
    · exact ⟨v,mem_inter.mpr ⟨by
        by_contra hn
        exact hv (mem_sdiff.mpr ⟨hs,hn⟩),mem_insert_self _ _⟩⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image H (fun z => (x z).val) hn
  obtain ⟨hxu,hnear⟩ := mem_inter.mp hu
  obtain ⟨hsu,_,he⟩ := (mem_filter.mp hxu).2
  let t := (x u).val+1
  have sub : seed t x ⊆ S := seed_sub x ((mem_filter.mp hsu).2.trans (Nat.le_succ _))
  have retained : v ∉ seed t x := by
    intro h
    have hx : v ∈ X := by
      by_contra hn'
      exact hv (mem_sdiff.mpr ⟨sub h,hn'⟩)
    exact Nat.not_lt_of_le (hmax v (mem_inter.mpr ⟨hx,mem_insert_self _ _⟩))
      (mem_filter.mp h).2
  have small : cnt G v (seed t x) < 2 := by
    refine lt_of_le_of_lt (card_le_card ?_) h1
    intro y hy
    obtain ⟨hyt,hadj⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub hyt,?_⟩,hadj⟩
    intro hyx
    exact Nat.not_lt_of_le (hmax y (mem_inter.mpr
      ⟨hyx,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj)⟩)) (mem_filter.mp hyt).2
  rcases mem_insert.mp hnear with heq | hadj
  · subst v
    exact (Nat.not_le_of_lt small (own_two G he hd)).elim
  have hnp : ¬passes G t u v x :=
    fun h => Nat.not_le_of_lt small (passed_two G h retained)
  obtain ⟨hab,hz⟩ := (near_dichotomy G he ((G.mem_neighborFinset _ _).mp hadj) hd).resolve_left hnp
  have hle := (zero_others G hz).1
  have hns : v ∉ S := by
    intro hv'
    have hx : v ∈ X := by
      by_contra hn'
      exact hv (mem_sdiff.mpr ⟨hv',hn'⟩)
    obtain ⟨hs,_,he'⟩ := (mem_filter.mp hx).2
    have hsub := seed_sub x ((mem_filter.mp hs).2.trans (Nat.le_succ _))
    have hle' := (own_two G he' hd).trans (cnt_mono G v hsub)
    omega
  have hone := h0.resolve_left hns
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd,le_antisymm hle hone,hns⟩,?_⟩
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hxu,hab ▸ hnp⟩,hab.symm⟩

theorem trimmed (a : V → V) (x : World V) :
    Trim G (seed 574 x) (seed 574 x \ remove G a x) (forced G a x) := by
  refine ⟨sdiff_subset,inter_subset_left,?_,?_⟩
  · intro v hd h
    by_contra! he
    have hf := local_loss G a x hd he.1 (h.imp_right (fun k => by omega)) he.2
      (h.elim Or.inr fun k => Or.inl (by omega))
    obtain ⟨_,_,hk,hn⟩ := mem_filter.mp (mem_inter.mp hf).1
    exact (Nat.not_le_of_lt (show cnt G v (seed 574 x) < 2 by omega)) (h.resolve_left hn)
  · intro v hv
    obtain ⟨h1,hf⟩ := mem_sdiff.mp hv
    obtain ⟨_,hd,hk,hn⟩ := mem_filter.mp h1
    by_contra! h
    exact hf (local_loss G a x hd (fun hv' => hn (mem_sdiff.mp hv').1)
      (Or.inr hk.ge) (by omega) (Or.inl (by omega)))

#print axioms free_count
#print axioms trimmed
end
end WoW389.Grid
