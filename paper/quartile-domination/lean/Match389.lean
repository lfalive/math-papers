import Tight389
import Mathlib.Combinatorics.Hall.Finite

/-! Cross matchings forced by large two-domination number. -/
open Finset SimpleGraph
namespace WoW389.Cross
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices outside the exceptional set must see at least two vertices of the
opposite side. A vertex in the exceptional set will be taken unconditionally. -/
def good (A T : Finset V) : Prop :=
  dominates G (A ∪ T) ∧ dominates G (Aᶜ ∪ T)

omit [Fintype V] [DecidableEq V] in
theorem lower {v : V} {A D : Finset V}
    (h : ∀ w ∈ A, G.Adj v w → w ∈ D) : cnt G v A ≤ cnt G v D := by
  refine card_le_card fun w hw => ?_
  obtain ⟨ha,he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨h w ha he,he⟩

/-- Each vertex cover of the crossing edges outside the exception set, together
with the exceptions, is a two-dominating set. -/
theorem vertex_cover {A T D : Finset V} (h : good G A T)
    (hc : ∀ x ∈ A \ T, ∀ y ∈ Aᶜ \ T, G.Adj x y → x ∈ D ∨ y ∈ D) :
    dominates G (D ∪ T) := by
  intro v hv
  obtain ⟨hd,ht⟩ : v ∉ D ∧ v ∉ T := by simpa using hv
  by_cases ha : v ∈ A
  · refine (h.2 v (by simp [ha,ht])).trans (lower G ?_)
    intro w hw he
    by_cases hw' : w ∈ T
    · exact mem_union_right _ hw'
    exact mem_union_left _ ((hc v (mem_sdiff.mpr ⟨ha,ht⟩) w
      (mem_sdiff.mpr ⟨(mem_union.mp hw).resolve_right hw',hw'⟩) he).resolve_left hd)
  · refine (h.1 v (by simp [ha,ht])).trans (lower G ?_)
    intro w hw he
    by_cases hw' : w ∈ T
    · exact mem_union_right _ hw'
    exact mem_union_left _ ((hc w (mem_sdiff.mpr ⟨(mem_union.mp hw).resolve_right hw',hw'⟩) v
      (mem_sdiff.mpr ⟨mem_compl.mpr ha,ht⟩) he.symm).resolve_right hd)

omit [Fintype V] in
def nbr (A B : Finset V) (x : A) := B.filter (G.Adj x)

/-- A quantitative Hall inequality, including a charge for the exceptions. -/
theorem deficit {A T : Finset V} (h : good G A T) (s : Finset ↥(A \ T)) :
    gamma G + s.card ≤ T.card + (A \ T).card +
      (s.biUnion (nbr G (A \ T) (Aᶜ \ T))).card := by
  let X := A \ T
  let Y := Aᶜ \ T
  let R := s.image Subtype.val
  let U := s.biUnion (nbr G X Y)
  have hsub : R ⊆ X := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact u.property
  have hc : dominates G (((X \ R) ∪ U) ∪ T) := by
    apply vertex_cover G h
    intro x hx y hy he
    by_cases hr : x ∈ R
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
      exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hy,he⟩⟩))
    · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hx,hr⟩))
  have hr : R.card = s.card := card_image_of_injective _ Subtype.coe_injective
  have h1 := (bound G hc).trans (card_union_le _ _)
  have h2 := card_union_le (X \ R) U
  have h3 := card_sdiff_add_card_eq_card hsub
  change gamma G + s.card ≤ T.card + X.card + U.card
  omega

omit [Fintype V] in
theorem hall_aux {X Y : Finset V} {k : ℕ}
    (hs : ∀ s : Finset X, s.card ≤ (s.biUnion (nbr G X Y)).card + k) :
    ∃ U : Finset X, X.card ≤ U.card + k ∧
      ∃ f : U → Y, Function.Injective f ∧ ∀ x, G.Adj x.val.val (f x).val := by
  classical
  let E := fun x : X => (nbr G X Y x).disjSum (univ : Finset (Fin k))
  have hh : ∀ s : Finset X, s.card ≤ (s.biUnion E).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · simp
    let H := (s.biUnion (nbr G X Y)).disjSum (univ : Finset (Fin k))
    have hu' : H ⊆ s.biUnion E := by
      intro a ha
      rcases mem_disjSum.mp ha with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
      · obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨b,hb,mem_disjSum.mpr (Or.inl ⟨x,hx,rfl⟩)⟩
      · exact mem_biUnion.mpr ⟨u,hu,mem_disjSum.mpr (Or.inr ⟨y,hy,rfl⟩)⟩
    refine le_trans ?_ (card_le_card hu')
    simpa [H,card_disjSum] using hs s
  obtain ⟨g,hg,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' E).mp hh
  let U := (univ : Finset X).filter (fun x => ∃ v : V, Sum.inl v = g x)
  have hleft : ∀ x : U, ∃ y : Y, Sum.inl y.val = g x.val ∧ G.Adj x.val.val y.val := by
    intro x
    rcases mem_disjSum.mp (he x) with ⟨y,hy,heq⟩ | ⟨y,_,heq⟩
    · exact ⟨⟨y,(mem_filter.mp hy).1⟩,heq,(mem_filter.mp hy).2⟩
    · obtain ⟨z,hz⟩ := (mem_filter.mp x.property).2
      exact (Sum.inl_ne_inr (hz.trans heq.symm)).elim
  choose f hf hff using hleft
  have hc : (Uᶜ : Finset X).card ≤ k := by
    have hsub : (Uᶜ : Finset X).image g ⊆
        (∅ : Finset V).disjSum (univ : Finset (Fin k)) := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      rcases mem_disjSum.mp (he x) with ⟨y,_,heq⟩ | h
      · exact (mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,y,heq⟩)).elim
      · exact mem_disjSum.mpr (Or.inr h)
    have hc' := card_le_card hsub
    simpa [card_image_of_injective _ hg] using hc'
  have hu := card_compl_add_card U
  rw [Fintype.card_coe] at hu
  refine ⟨U,by omega,f,?_,hff⟩
  intro x y h
  apply Subtype.ext
  apply hg
  rw [← hf,← hf,h]

theorem matching {A T : Finset V} (h : good G A T) :
    ∃ U : Finset ↥(A \ T), gamma G ≤ U.card + T.card ∧
      ∃ f : U → ↥(Aᶜ \ T), Function.Injective f ∧ ∀ x, G.Adj x.val.val (f x).val := by
  let X := A \ T
  let Y := Aᶜ \ T
  let k := T.card + X.card - gamma G
  have h0 := deficit G h ∅
  simp only [card_empty,biUnion_empty,add_zero] at h0
  have hs : ∀ s : Finset X, s.card ≤ (s.biUnion (nbr G X Y)).card + k := by
    intro s
    have h1 := deficit G h s
    unfold k X Y
    omega
  obtain ⟨U,hu,hf⟩ := hall_aux G hs
  refine ⟨U,?_,hf⟩
  unfold k X at hu
  omega

/-- In particular a maximum cut has a crossing matching of size at least
the two-domination number minus the number of vertices of degree at most two.
The matching uses no vertex of degree at most two. -/
theorem maximum {A : Finset V} (h : maximal G A) :
    ∃ U : Finset ↥(A \ low G), gamma G ≤ U.card + (low G).card ∧
      ∃ f : U → ↥(Aᶜ \ low G), Function.Injective f ∧ ∀ x, G.Adj x.val.val (f x).val :=
  matching G ⟨max_dominates G h,max_dominates G (max_compl G h)⟩

/-- At equality, every partition into two two-dominating sets admits a
perfect matching across the partition. -/
theorem perfect {A : Finset V} (ha : dominates G A) (hb : dominates G Aᶜ)
    (hg : Fintype.card V = 2 * gamma G) :
    ∃ f : A ≃ ↥(Aᶜ), ∀ x, G.Adj x.val (f x).val := by
  have hca := bound G ha
  have hcb := bound G hb
  have hcards := card_compl_add_card A
  have hh : ∀ s : Finset A, s.card ≤ (s.biUnion (nbr G A Aᶜ)).card := by
    have hs := deficit G (A := A) (T := ∅) ⟨by simpa using ha,by simpa using hb⟩
    rw [sdiff_empty,sdiff_empty,card_empty,zero_add] at hs
    intro s
    have h1 := hs s
    omega
  obtain ⟨g,hg',he⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hh
  let f : A → ↥(Aᶜ) := fun x => ⟨g x,(mem_filter.mp (he x)).1⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro x y hxy
      exact hg' (congrArg Subtype.val hxy)
    · rw [Fintype.card_coe,Fintype.card_coe]
      omega
  exact ⟨Equiv.ofBijective f hf,fun x => (mem_filter.mp (he x)).2⟩

theorem tight4_perfect (hn : 2 < Fintype.card V) (hq : quart G = 4)
    (hm : 3 ≤ mult G) (hf : fails G) {A : Finset V} (h : maximal G A) :
    ∃ f : A ≃ ↥(Aᶜ), ∀ x, G.Adj x.val (f x).val := by
  obtain ⟨hz,hcard,hgamma,_⟩ := tight4 G hn hq hm hf
  exact perfect G (by simpa [hz] using max_dominates G h)
    (by simpa [hz] using max_dominates G (max_compl G h)) (by omega)

#print axioms vertex_cover
#print axioms maximum
#print axioms perfect
#print axioms tight4_perfect

end WoW389.Cross
