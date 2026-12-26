import MergePoint
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


def rest (P : Finset V) (u v : V) := P.filter (fun i => i ≠ u ∧ i ≠ v)

omit [Fintype V] in
lemma rest_sub (P : Finset V) (u v : V) : rest P u v ⊆ P := filter_subset _ _

omit [Fintype V] in
lemma rest_left (P : Finset V) (u v : V) : u ∉ rest P u v := by simp [rest]
omit [Fintype V] in
lemma rest_right (P : Finset V) (u v : V) : v ∉ rest P u v := by simp [rest]

structure Forced (G : SimpleGraph V) (p : V → ℕ) (P W : Finset V) (u v w : V) : Prop where
  edge : (parityBad G p).Adj u v
  left : pointed (parityBad G p) (parityOptionalHost G p) P W u w
  right : pointed (parityBad G p) (parityOptionalHost G p) P W v w
  busy : 1 ≤ dg (parityBad G p) w

variable {G : SimpleGraph V} {p : V → ℕ}
local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G
variable {P W Q : Finset V} {u v w x y z : V}

lemma Forced.shorter (h : Forced G p P W u v w) : (rest P u v).card < P.card :=
  card_lt_card ⟨rest_sub _ _ _,fun he => rest_left _ _ _ (he h.left.1)⟩

lemma rest_mate (hs : StateCut G p P W) (hc : GoodCut G p)
    (h : Forced G p P W u v w) (hx : x ∈ rest P u v) (he : (K).Adj x y) (hy : y ∈ P) :
    y ∈ rest P u v := by
  obtain ⟨_,hxu,hxv⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hy,?_,?_⟩
  · intro e
    subst y
    exact hxv (sole (hc.small u (hs.one h.left.1)) he.symm h.edge)
  intro e
  subst y
  exact hxu (sole (hc.small v (hs.one h.right.1)) he.symm h.edge.symm)

lemma single_remains (hs : StateCut G p P W) (hc : GoodCut G p)
    (h : Forced G p P W u v w) (hx : x ∈ rest P u v) :
    (room K O (insert w W) x).Nonempty := by
  obtain ⟨hx',hxu,hxv⟩ := mem_filter.mp hx
  by_contra hn
  have only : room K O W x = {w} := by
    obtain ⟨a,ha⟩ := (hs.live x hx').2.2
    have he (i) (hi : i ∈ room K O W x) : i=w := by
      by_contra hne
      obtain ⟨he,hf,ht⟩ := room_mem.mp hi
      exact hn ⟨i,room_mem.mpr ⟨he,hf,by simp [hne,ht]⟩⟩
    exact eq_singleton_iff_unique_mem.mpr ⟨(he _ ha) ▸ ha,he⟩
  have hpt : pointed K O P W x w := ⟨hx',only⟩
  have he := (hs.unique_point hc hpt h.left h.busy).resolve_left hxu
  exact hxv (sole (hc.small u (hs.one h.left.1)) he.symm h.edge)

lemma third_unique (hs : StateCut G p P W) (hc : GoodCut G p)
    (h : Forced G p P W u v w) (hx : x ∈ rest P u v) (hy : y ∈ rest P u v)
    (h1 : (O).Adj x w) (h2 : (O).Adj y w) : x=y := by
  by_contra hn
  obtain ⟨_,hxu,hxv⟩ := mem_filter.mp hx
  obtain ⟨_,hyu,hyv⟩ := mem_filter.mp hy
  have hf : ({x,y,u,v} : Finset V) ⊆ (O).neighborFinset w := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl|rfl|rfl|rfl
    · exact h1.symm
    · exact h2.symm
    · exact (pointed_data h.left).1.symm
    exact (pointed_data h.right).1.symm
  have hd := card_le_card hf
  rw [show ({x,y,u,v} : Finset V).card=4 by simp [hn,hxu,hxv,hyu,hyv,h.edge.ne],
    card_neighborFinset_eq_degree,←dg_eq,(hs.wide hc h.left h.busy).2] at hd
  omega

theorem advance (hs : StateCut G p P W) (hc : GoodCut G p) (ho : Optimal G p)
    (h : Forced G p P W u v w) : StateCut G p (rest P u v) (insert w W) := by
  have hq := rest_sub P u v
  have hw0 := hs.zero hc h.left.1 (pointed_data h.left).1
  obtain ⟨hw1,hw2⟩ := hs.wide hc h.left h.busy
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hs.mate (hq hx)
    exact ⟨hs.one (hq hx),⟨y,rest_mate hs hc h hx he hy,he⟩,single_remains hs hc h hx⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨hw0,hw1,hw2,fun _ hx _ hy => third_unique hs hc h hx hy⟩
    obtain ⟨h1,h2,h3,h4⟩ := hs.used _ hi
    exact ⟨h1,h2,h3,fun _ hx _ hy => h4 _ (hq hx) _ (hq hy)⟩
  exact bill_step hs hc hq hw0 (pointed_data h.left).2.2
    (by rw [delta,ite_eq_right (pointed_data h.left).2.2,hw1,hw2];omega)
    (four_children hs hc ho h.left h.right h.edge h.busy hq (rest_left _ _ _) (rest_right _ _ _))

#print axioms single_remains
#print axioms third_unique
#print axioms advance
end
end ClackyTLIR.Split
