import Tight389

/-! Extending partially prescribed two-dominating sets. -/
open Finset SimpleGraph
namespace WoW389
namespace Extend
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def split (W A B X Y : Finset V) : Prop :=
  A ⊆ X ∧ B ⊆ Y ∧ Disjoint X Y ∧ X ∪ Y = W

omit [Fintype V] in
theorem split_symm {W A B X Y : Finset V} (s : split W A B X Y) : split W B A Y X :=
  ⟨s.2.1,s.1,s.2.2.1.symm,by rw [union_comm,s.2.2.2]⟩

omit [Fintype V] in
theorem split_transfer {W A B X Y : Finset V} (s : split W A B X Y)
    {v : V} (h : v ∈ Y) (hb : v ∉ B) : split W A B (insert v X) (Y.erase v) := by
  refine ⟨s.1.trans (subset_insert _ _),?_,?_,?_⟩
  · intro u hu
    exact mem_erase.mpr ⟨fun e => hb (e ▸ hu),s.2.1 hu⟩
  · exact disjoint_left.mpr fun u hu hu' =>
      (mem_insert.mp hu).elim (mem_erase.mp hu').1
        fun hu => disjoint_left.mp s.2.2.1 hu (mem_erase.mp hu').2
  · rw [← s.2.2.2]
    ext u
    by_cases e : u = v
    · simp [e,h]
    · simp [e]

def best (W A B X Y : Finset V) : Prop :=
  split W A B X Y ∧ ∀ X' Y', split W A B X' Y' → edges G X' Y' ≤ edges G X Y

omit [Fintype V] in
theorem best_symm {W A B X Y : Finset V} (s : best G W A B X Y) : best G W B A Y X :=
  ⟨split_symm s.1, fun X' Y' h => by
    rw [edges_symm G X' Y',edges_symm G Y X]
    exact s.2 _ _ (split_symm h)⟩

theorem best_exists {W A B : Finset V} (ha : A ⊆ W) (hb : B ⊆ W) (hd : Disjoint A B) :
    ∃ X Y, best G W A B X Y := by
  classical
  let S : Finset (Finset V × Finset V) := univ.filter fun z => split W A B z.1 z.2
  have h : split W A B A (W \ A) :=
    ⟨Subset.rfl, fun u hu => mem_sdiff.mpr ⟨hb hu,fun h => disjoint_left.mp hd h hu⟩,
      disjoint_left.mpr fun u h hu => (mem_sdiff.mp hu).2 h,union_sdiff_of_subset ha⟩
  obtain ⟨⟨X,Y⟩,h',hmax⟩ := exists_max_image S (fun z => edges G z.1 z.2)
    ⟨(A,W \ A),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨X,Y,(mem_filter.mp h').2,fun X' Y' h'' => hmax (X',Y') (mem_filter.mpr ⟨mem_univ _,h''⟩)⟩

omit [Fintype V] in
theorem split_across {W A B X Y : Finset V} (s : best G W A B X Y)
    {v : V} (h : v ∈ Y) (hb : v ∉ B) : cnt G v Y ≤ cnt G v X := by
  have hmax := s.2 _ _ (split_transfer s.1 h hb)
  have hx : v ∉ X := fun hx => disjoint_left.mp s.1.2.2.1 hx h
  have he : edges G Y X = cnt G v X + edges G (Y.erase v) X := by
    simpa only [insert_erase h] using edge_ins G (notMem_erase v Y) X
  have hc : cnt G v (Y.erase v) = cnt G v Y := by
    have eq : (Y.erase v).filter (G.Adj v) = Y.filter (G.Adj v) := by
      ext w
      by_cases he : w = v
      · subst w; simp
      · simp [he]
    exact congrArg card eq
  rw [edge_ins G hx, hc, edges_symm G X (Y.erase v), edges_symm G X Y, he] at hmax
  omega

omit [Fintype V] in
theorem cnt_union (v : V) {X Y : Finset V} (h : Disjoint X Y) :
    cnt G v (X ∪ Y) = cnt G v X + cnt G v Y := by
  unfold cnt
  rw [filter_union,card_union_of_disjoint]
  exact disjoint_left.mpr fun u hu hu' => disjoint_left.mp h (mem_filter.mp hu).1 (mem_filter.mp hu').1


/-- Vertices in `B` are assigned to the second side. Vertices in `R` are assigned
to neither side and must see both. Vertices in `T` are assigned to both. -/
def support (A B R T : Finset V) : Prop :=
  ∀ v ∈ B ∪ R, 2 ≤ cnt G v (A ∪ T)

theorem best_dominates {A B R T X Y E : Finset V}
    (hrt : Disjoint R T) (s : best G (R ∪ T)ᶜ A B X Y)
    (hs : support G A B R T)
    (hf : ∀ v ∈ (R ∪ T)ᶜ, v ∉ A → v ∉ B → v ∉ E →
      cnt G v R + 3 ≤ G.degree v + cnt G v T) :
    dominates G ((X ∪ T) ∪ (Y ∩ E)) := by
  intro v hv
  by_cases h : v ∈ B ∪ R
  · refine (hs v h).trans (cnt_mono G _ ?_)
    exact (union_subset_union s.1.1 (Subset.refl T)).trans subset_union_left
  obtain ⟨⟨hb,hr⟩,hx,ht,hy⟩ :
      (v ∉ B ∧ v ∉ R) ∧ v ∉ X ∧ v ∉ T ∧ (v ∈ Y → v ∉ E) := by
    simpa using And.intro h hv
  have hw : v ∈ (R ∪ T)ᶜ := by simp [hr,ht]
  have hyv : v ∈ Y := (mem_union.mp (s.1.2.2.2.symm ▸ hw : v ∈ X ∪ Y)).resolve_left hx
  have h1 := split_across G s hyv hb
  have h2 := hf v hw (fun ha => hx (s.1.1 ha)) hb (hy hyv)
  have h3 := cnt_sum G v (R ∪ T)
  rw [cnt_union G _ hrt,← s.1.2.2.2,cnt_union G _ s.1.2.2.1] at h3
  have hxt : Disjoint X T := disjoint_left.mpr fun u hu hut =>
    mem_compl.mp (show u ∈ (R ∪ T)ᶜ by rw [← s.1.2.2.2]; exact mem_union_left _ hu)
      (mem_union_right R hut)
  apply le_trans _ (cnt_mono G _ (subset_union_left (s₁ := X ∪ T)))
  rw [cnt_union G _ hxt]
  omega

/-- A pair of mutually supported sets can be extended by maximizing the cut on
the remaining graph, at the cost of one extra membership per exception. -/
theorem extend_aux {A B R T E : Finset V}
    (ha : A ⊆ (R ∪ T)ᶜ) (hb : B ⊆ (R ∪ T)ᶜ) (hab : Disjoint A B) (hrt : Disjoint R T)
    (hs : support G A B R T) (hs' : support G B A R T)
    (hf : ∀ v ∈ (R ∪ T)ᶜ, v ∉ A → v ∉ B → v ∉ E →
      cnt G v R + 3 ≤ G.degree v + cnt G v T) :
    2 * gamma G + R.card ≤ Fintype.card V + T.card + E.card := by
  obtain ⟨X,Y,s⟩ := best_exists G ha hb hab
  have h1 := (bound G (best_dominates G hrt s hs hf)).trans (card_union_le _ _)
  have h2 := (bound G (best_dominates G hrt (best_symm G s) hs'
    (fun v hv h1 h2 => hf v hv h2 h1))).trans (card_union_le _ _)
  have ht1 := card_union_le X T
  have ht2 := card_union_le Y T
  have hwn := card_compl_add_card (R ∪ T)
  rw [← s.1.2.2.2,card_union_of_disjoint s.1.2.2.1,card_union_of_disjoint hrt] at hwn
  have hxy : Disjoint (X ∩ E) (Y ∩ E) :=
    s.1.2.2.1.mono (inter_subset_left) (inter_subset_left)
  have hle : (X ∩ E).card + (Y ∩ E).card ≤ E.card := by
    rw [← card_union_of_disjoint hxy]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  omega

def exceptions (A B R T : Finset V) :=
  ((R ∪ T)ᶜ \ (A ∪ B)).filter fun v =>
    G.degree v + cnt G v T ≤ cnt G v R + 2 ∧ cnt G v (A ∪ T) ≤ 1 ∧ cnt G v (B ∪ T) ≤ 1

/-- Absorb vertices with at least two neighbours in a prescribed side before
maximizing the cut. Such vertices do not contribute to the exception count. -/
theorem extend {A B R T : Finset V}
    (ha : A ⊆ (R ∪ T)ᶜ) (hb : B ⊆ (R ∪ T)ᶜ) (hab : Disjoint A B) (hrt : Disjoint R T)
    (hs : support G A B R T) (hs' : support G B A R T) :
    2 * gamma G + R.card ≤ Fintype.card V + T.card + (exceptions G A B R T).card := by
  let W := (R ∪ T)ᶜ
  let X := A ∪ ((W \ B).filter fun v => 2 ≤ cnt G v (B ∪ T))
  let Y := B ∪ ((W \ X).filter fun v => 2 ≤ cnt G v (A ∪ T))
  have hx : X ⊆ W := union_subset ha ((filter_subset _ _).trans sdiff_subset)
  have hy : Y ⊆ W := union_subset hb ((filter_subset _ _).trans sdiff_subset)
  have hxy : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    rcases mem_union.mp hv' with h|h
    · rcases mem_union.mp hv with h'|h'
      · exact disjoint_left.mp hab h' h
      · exact (mem_sdiff.mp (mem_filter.mp h').1).2 h
    · exact (mem_sdiff.mp (mem_filter.mp h).1).2 hv
  apply extend_aux G hx hy hxy hrt
  · intro v hv
    refine le_trans ?_ (cnt_mono G _ (union_subset_union (show A ⊆ X from subset_union_left)
      (Subset.refl T)))
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h'|h'
      · exact hs v (mem_union_left _ h')
      · exact (mem_filter.mp h').2
    · exact hs v (mem_union_right _ h)
  · intro v hv
    refine le_trans ?_ (cnt_mono G _ (union_subset_union (show B ⊆ Y from subset_union_left)
      (Subset.refl T)))
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h'|h'
      · exact hs' v (mem_union_left _ h')
      · exact (mem_filter.mp h').2
    · exact hs' v (mem_union_right _ h)
  · intro v hv h1 h2 he
    have hu : v ∉ A := fun h => h1 (mem_union_left _ h)
    have hu' : v ∉ B := fun h => h2 (mem_union_left _ h)
    have h3 : ¬2 ≤ cnt G v (B ∪ T) := fun h =>
      h1 (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,hu'⟩,h⟩))
    have h4 : ¬2 ≤ cnt G v (A ∪ T) := fun h =>
      h2 (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,h1⟩,h⟩))
    by_contra! h
    exact he (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,by simp [hu,hu']⟩,by omega,by omega,by omega⟩)

#print axioms extend

def exposed (v : V) : Prop :=
  ∃ A B : Finset V, v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧
    support G A B {v} ∅ ∧ support G B A {v} ∅

/-- A vertex that could be sacrificed while preserving the prescribed sides
forces a degree-three neighbour outside both sides at equality. -/
theorem exposed_obstruction (hz : low G = ∅) (hg : Fintype.card V = 2 * gamma G)
    {A B : Finset V} {v : V} (ha : v ∉ A) (hb : v ∉ B) (hab : Disjoint A B)
    (hs : support G A B {v} ∅) (hs' : support G B A {v} ∅) :
    ∃ u, u ∉ A ∧ u ∉ B ∧ G.Adj u v ∧ G.degree u = 3 ∧ cnt G u A ≤ 1 ∧ cnt G u B ≤ 1 := by
  have h := extend G (A := A) (B := B) (R := {v}) (T := ∅)
    (by simpa using ha) (by simpa using hb) hab (by simp) hs hs'
  rw [card_singleton,card_empty,hg] at h
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (exceptions G A B {v} ∅).card by omega)
  obtain ⟨⟨_,hua,hubb⟩,hd,h1,h2⟩ :
      (u ≠ v ∧ u ∉ A ∧ u ∉ B) ∧ G.degree u + cnt G u ∅ ≤ cnt G u {v} + 2 ∧
      cnt G u A ≤ 1 ∧ cnt G u B ≤ 1 := by simpa [exceptions] using hu
  have h3 := high_only G hz u
  by_cases huv : G.Adj u v
  · have hc : cnt G u {v} = 1 := by rw [cnt,filter_singleton,ite_eq_left huv,card_singleton]
    exact ⟨u,hua,hubb,huv,by omega,h1,h2⟩
  · have hc : cnt G u {v} = 0 := by simp [cnt,huv]
    omega

open scoped Classical in
noncomputable def exposedSet := (univ : Finset V).filter (exposed G)

theorem exposed_limit (hz : low G = ∅) (hg : Fintype.card V = 2 * gamma G) :
    (exposedSet G).card ≤ 3 * freq G 3 := by
  classical
  let D := (univ : Finset V).filter fun v => G.degree v = 3
  have h1 : (exposedSet G).card ≤ edges G (exposedSet G) D := by
    calc (exposedSet G).card = ∑ _v ∈ exposedSet G, 1 := by simp
         _ ≤ edges G (exposedSet G) D := by
            refine sum_le_sum fun v hv => ?_
            obtain ⟨A,B,ha,hb,hab,hs,hs'⟩ := (mem_filter.mp hv).2
            obtain ⟨u,_,_,hu,hd,_⟩ := exposed_obstruction G hz hg ha hb hab hs hs'
            exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,hu.symm⟩⟩
  rw [edges_symm] at h1
  refine h1.trans ?_
  calc
    edges G D (exposedSet G) ≤ ∑ _v ∈ D, 3 := by
      refine sum_le_sum fun v hv => ?_
      have hd : G.degree v = 3 := (mem_filter.mp hv).2
      have := cnt_sum G v (exposedSet G)
      omega
    _ = 3 * freq G 3 := by simp [D,freq,mul_comm]

theorem tight4_limit (hn : 2 < Fintype.card V) (hq : quart G = 4)
    (hm : 3 ≤ mult G) (hf : fails G) :
    8 * (exposedSet G).card ≤ 3 * Fintype.card V := by
  obtain ⟨hz,hcard,hgamma,hfreq,_⟩ := tight4 G hn hq hm hf
  have := exposed_limit G hz (by omega)
  omega

#print axioms exposed_obstruction
#print axioms tight4_limit

end Extend
end WoW389
