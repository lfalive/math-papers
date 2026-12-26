import Dense389
open Finset
namespace WoW389
namespace Block
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable (T : Finset X) (E : X → Finset Y)

omit [DecidableEq X] in
theorem shut_diff {A U : Finset Y} (hA : shut T E A) (hU : shut T E U) :
    shut T E (A \ U) := by
  intro a ht h2 v hv he w hw
  obtain ⟨hx,hy⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨hA a ht h2 v hv hx hw,fun hz => hy (hU a ht h2 w hw hz hv)⟩

theorem small_split {A U : Finset Y} (hU : shut T E U) (hu : U ⊆ A) :
    (small T E U).card + (small T E (A \ U)).card = (small T E A).card := by
  have eq : small T E U ∪ small T E (A \ U) = small T E A := by
    ext a
    constructor
    · intro he
      rcases mem_union.mp he with h|h
      · obtain ⟨ha,h2,hs⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨ha,h2,hs.trans hu⟩
      · obtain ⟨ha,h2,hs⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨ha,h2,hs.trans sdiff_subset⟩
    · intro he
      obtain ⟨ha,h2,hs⟩ := mem_filter.mp he
      by_cases h : E a ⊆ U
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,h2,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,h2,fun v hv =>
          mem_sdiff.mpr ⟨hs hv,fun hv' => h (hU a ha h2 v hv hv')⟩⟩)
  have hd : Disjoint (small T E U) (small T E (A \ U)) :=
    (sep T E (show Disjoint U (A \ U) from disjoint_sdiff_self_right)).mono
       (small_in T E U) (small_in T E _)
  rw [← eq,card_union_of_disjoint hd]

theorem extract_tree (A : Finset Y) (hA : shut T E A)
    (hc : (small T E A).card < A.card) :
    ∃ U ⊆ A, shut T E U ∧ (small T E U).card + 1 = U.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have he : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨U,hs,hu,hcl,hk⟩ := extract T E he hA
    by_cases h : (small T E U).card < U.card
    · exact ⟨U,hs,hcl,by omega⟩
    have hc' := small_split T E hcl hs
    have hh : A \ U ⊂ A := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      obtain ⟨x,hx⟩ := hu
      exact (mem_sdiff.mp (h (hs hx))).2 hx
    have := card_sdiff_of_subset hs
    have := card_le_card hs
    obtain ⟨W,hw,hwc,hwc'⟩ :=
      ih _ hh (shut_diff T E hA hcl) (by omega)
    exact ⟨W,hw.trans sdiff_subset,hwc,hwc'⟩
end Block

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
def rows (K : Finset X) (E : X → Finset Y) (U : Finset Y) :=
  K.filter fun a => E a ⊆ U

def meet (K : Finset X) (N : X → Finset Y) (b : Y) :=
  K.filter fun a => b ∈ N a

structure Frame (K : Finset X) (D : Finset Y) (E : X → Finset Y) : Prop where
  pair : ∀ a ∈ K, (E a).card = 2
  inside : ∀ a ∈ K, E a ⊆ D

open Block
omit [DecidableEq X] [DecidableEq Y] in
theorem frame_shut {K : Finset X} {D : Finset Y} {E : X → Finset Y}
    (fr : Frame K D E) : shut K E D :=
  fun a ha _ _ _ _ => fr.inside a ha

omit [DecidableEq X] in
theorem rows_eq_small {K : Finset X} {D : Finset Y} {E : X → Finset Y}
    (fr : Frame K D E) (U : Finset Y) : rows K E U = small K E U := by
  ext x
  simp only [rows,small,mem_filter]
  exact ⟨fun h => ⟨h.1,fr.pair x h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

omit [DecidableEq X] in
theorem rows_all {K : Finset X} {D : Finset Y} {E : X → Finset Y}
    (fr : Frame K D E) : rows K E D = K :=
  filter_eq_self.mpr fr.inside

theorem tree_split {K : Finset X} {D : Finset Y} {E : X → Finset Y}
    (fr : Frame K D E) {A : Finset Y} (hA : shut K E A) (h : (rows K E A).card < A.card) :
    ∃ U ⊆ A, shut K E U ∧ (rows K E U).card + 1 = U.card ∧
      (rows K E U).card + (rows K E (A \ U)).card = (rows K E A).card := by
  simp only [rows_eq_small fr] at h ⊢
  obtain ⟨U,hU,hc,hk⟩ := extract_tree K E A hA h
  exact ⟨U,hU,hc,hk,small_split K E hc hU⟩

end WoW389
#print axioms WoW389.tree_split
