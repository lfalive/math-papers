import Witness389
open Finset
namespace WoW389
open Block
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {K R : Finset X} {D P : Finset Y} {E N : X → Finset Y} {b : Y}

/-- A marked set of four rows meeting an outside column. -/
structure Mark (K R : Finset X) (D P : Finset Y) (E N : X → Finset Y) (b : Y) : Prop where
  w : Witness K D P N
  fr : Frame K D E
  inc : ∀ x ∈ K, E x ⊆ N x
  out : b ∉ D
  pool : b ∈ P
  sub : R ⊆ K
  four : R.card = 4
  adj : ∀ x ∈ R, b ∈ N x

variable (m : Mark K R D P E N b)
include m

theorem Mark.black : Frame (K \ R) D E :=
  m.fr.restrict sdiff_subset

theorem Mark.size : (K \ R).card + 3 = D.card := by
  rw [card_sdiff_of_subset m.sub,m.four,m.w.size]
  have := card_le_card m.sub
  rw [m.four,m.w.size] at this
  omega

theorem Mark.partition (U : Finset Y) :
    (rows (K \ R) E U).card + (rows R E U).card = (rows K E U).card := by
  have eq : rows (K \ R) E U ∪ rows R E U = rows K E U := by
    ext a
    simp only [rows,mem_union,mem_filter,mem_sdiff]
    have := @m.sub a
    tauto
  have hd : Disjoint (rows (K \ R) E U) (rows R E U) :=
    (show Disjoint (K \ R) R from disjoint_sdiff_self_left).mono
      (filter_subset _ _) (filter_subset _ _)
  rw [← eq,card_union_of_disjoint hd]

theorem Mark.red_count {U : Finset Y} (hs : U ⊆ D)
    (hu : U.card + 2 ≤ D.card) :
    (rows (K \ R) E U).card + 4 ≤ U.card + 1 + (rows R E (D \ U)).card := by
  let A := rows (K \ R) E U
  let B := R \ rows R E (D \ U)
  have hn : b ∉ U := fun hb => m.out (hs hb)
  have hc := m.w.minimal (insert b U) (insert_subset m.pool (hs.trans m.w.sub))
    (by rw [card_insert_of_notMem hn]; omega)
  rw [card_insert_of_notMem hn] at hc
  have hz : A ∪ B ⊆ covered K N (insert b U) := by
    intro x hx
    rcases mem_union.mp hx with he|he
    · have hsub : A ⊆ rows K E U := filter_subset_filter _ sdiff_subset
      exact cov_mono K N (subset_insert _ _) (rows_hit m.fr m.inc U (hsub he))
    · obtain ⟨hr,hnr⟩ := mem_sdiff.mp he
      have hk := m.sub hr
      have hnot : ¬E x ⊆ D \ U := fun h => hnr (mem_filter.mpr ⟨hr,h⟩)
      obtain ⟨v,hv,hv'⟩ := not_subset.mp hnot
      have hvu : v ∈ U := by
        by_contra h
        exact hv' (mem_sdiff.mpr ⟨m.fr.inside x hk hv,h⟩)
      have hne : b ≠ v := fun e => hn (e ▸ hvu)
      exact mem_filter.mpr ⟨hk,pair_hit (m.adj x hr) (m.inc x hk hv) (mem_insert_self _ _)
        (mem_insert_of_mem hvu) hne⟩
  have hd : Disjoint A B := (show Disjoint (K \ R) R from disjoint_sdiff_self_left).mono
    (filter_subset _ _) sdiff_subset
  have hh := (card_le_card hz).trans hc
  rw [card_union_of_disjoint hd] at hh
  have hb : rows R E (D \ U) ⊆ R := filter_subset _ _
  have ha := card_le_card hb
  unfold B A at hh
  rw [card_sdiff_of_subset hb,m.four] at hh
  rw [m.four] at ha
  omega

theorem Mark.internal {U : Finset Y} (hs : U ⊆ D) (hu : U.card < D.card)
    (hcl : shut (K \ R) E U) (he : (rows (K \ R) E U).card + 1 = U.card) :
    (rows R E U).card ≤ 1 ∧
    (2 ≤ U.card → (rows R E U).card = 1) ∧
    (U.card + 2 ≤ D.card → (rows R E (D \ U)).card = 2) := by
  have hm := m.w.bound_rows m.fr m.inc hs hu
  rw [← m.partition] at hm
  have hsub : D \ U ⊆ D := sdiff_subset
  have hc := card_sdiff_of_subset hs
  have hb := small_split (K \ R) E hcl hs
  rw [← rows_eq_small m.black,← rows_eq_small m.black,← rows_eq_small m.black,
    rows_all m.black] at hb
  have hsize := m.size
  refine ⟨by omega,?_,?_⟩
  · intro h
    have hx := m.red_count hsub (by omega)
    have eq : D \ (D \ U) = U := by
      ext y
      simp only [mem_sdiff]
      have hh := @hs y
      tauto
    rw [eq] at hx
    omega
  · intro h
    have hx := m.red_count hs h
    have hw := m.w.bound_rows m.fr m.inc hsub (by omega)
    rw [← m.partition] at hw
    omega



omit m [DecidableEq X] in
theorem red_tally {U V W : Finset Y} (fr : Frame R D E)
    (huv : Disjoint U V) (huw : Disjoint U W) (hvw : Disjoint V W)
    (hall : U ∪ V ∪ W = D) :
    (rows R E (D \ U)).card + (rows R E (D \ V)).card +
    (rows R E (D \ W)).card =
    R.card + (rows R E U).card + (rows R E V).card + (rows R E W).card := by
  have he : R.card = ∑ _x ∈ R, (1 : ℕ) := by simp
  unfold rows
  simp only [card_filter]
  rw [he]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp (fr.pair x hx)
  have hi := fr.inside x hx
  rw [hpair] at hi ⊢
  have ha : a ∈ D := hi (by simp)
  have hb : b ∈ D := hi (by simp)
  have ha' := ha
  have hb' := hb
  rw [← hall,mem_union,mem_union] at ha' hb'
  have ϕ : ∀ S : Finset Y, ({a,b} : Finset Y) ⊆ S ↔ a ∈ S ∧ b ∈ S := by
    intro S
    rw [insert_subset_iff,singleton_subset_iff]
  simp only [ϕ,mem_sdiff,ha,hb,true_and]
  rw [disjoint_left] at huv huw hvw
  grind

end WoW389
