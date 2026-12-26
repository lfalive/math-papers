import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/- An incidence lemma used in the q = 4 exchange argument. -/
open Finset
namespace WoW389.Block
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable (T : Finset X) (E : X → Finset Y)

def owns (U : Finset Y) : Finset X :=
  T.filter fun a => 2 ≤ (E a ∩ U).card ∧ (E a \ U).card ≤ 1
def small (U : Finset Y) : Finset X :=
  T.filter fun a => (E a).card = 2 ∧ E a ⊆ U
def shut (U : Finset Y) : Prop :=
  ∀ a ∈ T, (E a).card = 2 → ∀ v ∈ E a, v ∈ U → E a ⊆ U

omit [DecidableEq X] in
theorem owns_mono {U W : Finset Y} (h : U ⊆ W) : owns T E U ⊆ owns T E W := by
  intro a ha
  obtain ⟨ha,hs,hb⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,hs.trans (card_le_card (inter_subset_inter Subset.rfl h)),
    (card_le_card (sdiff_subset_sdiff Subset.rfl h)).trans hb⟩

omit [DecidableEq X] in
theorem small_in (U : Finset Y) : small T E U ⊆ owns T E U := by
  intro a ha
  obtain ⟨ha,he,hs⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,by rw [inter_eq_left.mpr hs,he],by
    rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty]; decide⟩

omit [DecidableEq X] in
theorem sep {U W : Finset Y} (h : Disjoint U W) :
    Disjoint (owns T E U) (owns T E W) := by
  apply disjoint_left.mpr
  intro a ha hb
  have hsub : E a ∩ W ⊆ E a \ U := fun y hy =>
    mem_sdiff.mpr ⟨(mem_inter.mp hy).1,fun hu =>
      disjoint_left.mp h hu (mem_inter.mp hy).2⟩
  have h1 := (mem_filter.mp ha).2.2
  have h2 := (mem_filter.mp hb).2.1
  have := card_le_card hsub
  omega

theorem extract {A : Finset Y} (ha : A.Nonempty) (hcl : shut T E A) :
    ∃ U ⊆ A, U.Nonempty ∧ shut T E U ∧ U.card ≤ (small T E U).card + 1 := by
  let c := A.powerset.filter fun U => U.card ≤ (small T E U).card+1
  obtain ⟨u,hu⟩ := ha
  have hs : ({u} : Finset Y) ∈ c := by simp [c,hu]
  obtain ⟨U,hU,hmax⟩ := exists_max_image c Finset.card ⟨_,hs⟩
  have h1 := hmax _ hs
  rw [card_singleton] at h1
  obtain ⟨hb,hk⟩ := mem_filter.mp hU
  have sub := mem_powerset.mp hb
  refine ⟨U,sub,card_pos.mp h1,?_,hk⟩
  intro a hat hsz v hva hvU w hwa
  by_contra hn
  have hne : v ≠ w := by intro h; subst w; contradiction
  have hpair : E a = {v,w} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    · rw [hsz,card_pair hne]
  have hn' : a ∉ small T E U :=
    fun h => hn ((mem_filter.mp h).2.2 hwa)
  have hh : insert a (small T E U) ⊆ small T E (insert w U) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · refine mem_filter.mpr ⟨hat,hsz,?_⟩
      rw [hpair]
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_insert_of_mem hvU
      · exact mem_insert_self _ _
    · obtain ⟨hx,hs,hsub⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hx,hs,hsub.trans (subset_insert _ _)⟩
  have hcard := card_le_card hh
  rw [card_insert_of_notMem hn'] at hcard
  have hmem : insert w U ∈ c := by
    refine mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (hcl a hat hsz v hva (sub hvU) hwa) sub),?_⟩
    rw [card_insert_of_notMem hn]
    omega
  have := hmax _ hmem
  rw [card_insert_of_notMem hn] at this
  omega



theorem small_sum (U : Finset Y) (hU : U.Nonempty)
    (hc : U.card ≤ (small T E U).card+1)
    (he : (owns T E U).card = U.card) :
    (∑ a ∈ owns T E U, (E a).card) < 3*U.card := by
  have sub := small_in T E U
  have hs : ∑ a ∈ small T E U, (E a).card = (small T E U).card * 2 := by
    have hz := sum_congr (s₁ := small T E U) (s₂ := small T E U)
      (f := fun a => (E a).card) (g := fun _ => 2)
      rfl (fun _ h => (mem_filter.mp h).2.1)
    simpa [smul_eq_mul] using hz
  have hbig : ∑ a ∈ owns T E U \ small T E U, (E a).card ≤
      (owns T E U \ small T E U).card * (U.card+1) := by
    simp only [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a ha
    have e := (mem_filter.mp (mem_sdiff.mp ha).1).2.2
    have h := card_sdiff_add_card_inter (E a) U
    have := card_le_card (inter_subset_right (s₁ := E a) (s₂ := U))
    omega
  rw [card_sdiff_of_subset sub,he] at hbig
  have hsum := sum_sdiff sub (f := fun a => (E a).card)
  have hp := card_pos.mpr hU
  have hle := card_le_card sub
  have hx : U.card - (small T E U).card = 0 ∨ U.card - (small T E U).card = 1 := by omega
  rcases hx with hx|hx <;> rw [hx] at hbig <;> simp only [zero_mul,one_mul] at hbig <;> omega

theorem closed_count (C : Finset Y)
    (h0 : ∀ U : Finset Y, U.Nonempty → U ⊆ C → shut T E U →
      U.card ≤ (small T E U).card+1 → U.card ≤ (owns T E U).card)
    (A : Finset Y) (ha : A ⊆ C) (hcl : shut T E A) :
    A.card ≤ (owns T E A).card ∧
    ((owns T E A).card = A.card → A.Nonempty →
      (∑ a ∈ owns T E A, (E a).card) < 3*A.card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A.Nonempty
    · obtain ⟨U,hsub,hu,hs,hk⟩ := extract T E he hcl
      have h1 := h0 U hu (hsub.trans ha) hs hk
      by_cases ee : U = A
      · subst U
        exact ⟨h1,fun h _ => small_sum T E A he hk h⟩
      let W := A \ U
      have hw : W ⊆ A := sdiff_subset
      have hwu : Disjoint U W := disjoint_sdiff_self_right
      have hsmall : W ⊂ A := by
        refine ⟨hw,fun h => ?_⟩
        obtain ⟨x,hx⟩ := hu
        exact (mem_sdiff.mp (h (hsub hx))).2 hx
      have hne : W.Nonempty := sdiff_nonempty.mpr (fun h => ee (Subset.antisymm hsub h))
      have hwc : shut T E W := by
        intro a ht h2 v hv he w hw'
        obtain ⟨hx,hy⟩ := mem_sdiff.mp he
        exact mem_sdiff.mpr ⟨hcl a ht h2 v hv hx hw',fun hz => hy (hs a ht h2 w hw' hz hv)⟩
      obtain ⟨h2,h3⟩ := ih W hsmall (hw.trans ha) hwc
      have hsep := sep T E hwu
      have hinc : owns T E U ∪ owns T E W ⊆ owns T E A :=
        union_subset (owns_mono T E hsub) (owns_mono T E hw)
      have hwcard : W.card + U.card = A.card := by
        rw [show W = A \ U from rfl,card_sdiff_of_subset hsub]
        exact Nat.sub_add_cancel (card_le_card hsub)
      have hi := card_le_card hinc
      rw [card_union_of_disjoint hsep] at hi
      refine ⟨by omega,fun h _ => ?_⟩
      have hunion := eq_of_subset_of_card_le hinc (by rw [card_union_of_disjoint hsep]; omega)
      have hl := small_sum T E U hu hk (by omega)
      have hr := h3 (by omega) hne
      rw [← hunion,sum_union hsep]
      omega
    · simp [not_nonempty_iff_eq_empty.mp he]

end WoW389.Block
