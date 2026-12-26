import Block389
open Finset WoW389.Block
namespace WoW389
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable (R : Finset X) (B : Finset Y) (N : X → Finset Y)
def covered (D : Finset Y) : Finset X :=
  R.filter fun a => 2 ≤ (N a ∩ D).card

omit [DecidableEq X] in
theorem cov_mono {C D : Finset Y} (h : C ⊆ D) :
    covered R N C ⊆ covered R N D := by
  intro a ha
  obtain ⟨ha,hb⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,hb.trans (card_le_card (inter_subset_inter Subset.rfl h))⟩

theorem saturated (h : ∀ a ∈ R, 2 ≤ (N a ∩ B).card) (hB : B.Nonempty)
    (bad : ∀ D ⊆ B, (covered R N D).card ≤ D.card) :
    ∃ C ⊆ B, C.Nonempty ∧
      (∀ a ∈ R, ∀ v ∈ C, v ∈ N a → a ∈ covered R N C) ∧
      (∀ D ⊆ C, D.Nonempty →
        (covered R N D).card + C.card ≤ (covered R N C).card + D.card) := by
  let F := B.powerset.filter Finset.Nonempty
  have hF : F.Nonempty := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hB⟩⟩
  let loss := fun (D : Finset Y) => D.card - (covered R N D).card
  obtain ⟨D,hD,hd⟩ := exists_min_image F loss hF
  let best := F.filter fun A => loss A = loss D
  obtain ⟨C,hC,hc⟩ := exists_max_image best Finset.card
    ⟨D,mem_filter.mpr ⟨hD,rfl⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hC
  obtain ⟨hs,hne⟩ := mem_filter.mp h1
  have sub := mem_powerset.mp hs
  have minloss : ∀ A ⊆ B, A.Nonempty →
      (covered R N A).card + C.card ≤ (covered R N C).card + A.card := by
    intro A hb hn
    have hl := hd A (mem_filter.mpr ⟨mem_powerset.mpr hb,hn⟩)
    have hh := bad A hb
    have hh' := bad C sub
    unfold loss at *
    omega
  refine ⟨C,sub,hne,?_,fun A h => minloss A (h.trans sub)⟩
  intro a ha u hu hu'
  by_contra he
  have hn : ¬N a ∩ B ⊆ C := by
    intro hx
    have hi : N a ∩ B ⊆ N a ∩ C := fun _ hh => mem_inter.mpr ⟨(mem_inter.mp hh).1,hx hh⟩
    exact he (mem_filter.mpr ⟨ha,(h _ ha).trans (card_le_card hi)⟩)
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  have hba : insert v C ⊆ B := insert_subset (mem_inter.mp hv).2 sub
  have he' : insert a (covered R N C) ⊆ covered R N (insert v C) := by
    refine insert_subset (mem_filter.mpr ⟨ha,?_⟩) (cov_mono R N (subset_insert _ _))
    have hz : ({v,u} : Finset Y) ⊆ N a ∩ insert v C := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hh
      · exact mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_insert_self _ _⟩
      · have := mem_singleton.mp hh
        subst x
        exact mem_inter.mpr ⟨hu',mem_insert_of_mem hu⟩
    have ht := card_le_card hz
    rw [card_pair (show v ≠ u by intro e; subst v; contradiction)] at ht
    exact ht
  have hm := minloss _ hba (insert_nonempty _ _)
  have hvv := card_le_card he'
  rw [card_insert_of_notMem he] at hvv
  have hs' : loss (insert v C) = loss D := by
    rw [← h2]
    unfold loss
    rw [card_insert_of_notMem hv'] at hm ⊢
    omega
  have hx := hc (insert v C) (mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr hba,insert_nonempty _ _⟩,hs'⟩)
  rw [card_insert_of_notMem hv'] at hx
  omega

theorem incidence (h : ∀ a ∈ R, 2 ≤ (N a ∩ B).card) (hB : B.Nonempty)
    (h3 : ∀ v ∈ B, 3 ≤ (R.filter fun a => v ∈ N a).card) :
    ∃ D ⊆ B, D.card < (covered R N D).card := by
  by_contra! bad
  obtain ⟨C,hC,hne,sat,mx⟩ := saturated R B N h hB bad
  let T := covered R N C
  let E := fun a => N a ∩ C
  have hsum : 3 * C.card ≤ ∑ a ∈ T, (E a).card := by
    calc
      _ = ∑ _v ∈ C, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ C, (T.filter fun a => v ∈ N a).card := by
        refine sum_le_sum fun v hv => (h3 v (hC hv)).trans (card_le_card ?_)
        intro a ha
        obtain ⟨ha,hh⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨sat a ha v hv hh,hh⟩
      _ = _ := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← card_filter]
        exact congrArg card (by ext; simp [E,and_comm])
  have htc : (owns T E C).card ≤ C.card :=
    (card_le_card (filter_subset _ _)).trans (bad C hC)
  have closed : shut T E C := fun _ _ _ _ _ _ => inter_subset_right
  have h0 : ∀ U : Finset Y, U.Nonempty → U ⊆ C → shut T E U →
      U.card ≤ (small T E U).card+1 → U.card ≤ (owns T E U).card := by
    intro U hu hs hcl hk
    by_cases he : U = C
    · subst U
      by_contra! hz
      have hh := card_le_card (small_in T E C)
      have hi : (small T E C).card ≤ T.card := card_le_card (filter_subset _ _)
      have ht : T.card ≤ (owns T E C).card := by
        apply card_le_card
        intro a ha
        have ss : E a ⊆ C := inter_subset_right
        exact mem_filter.mpr ⟨ha,by rw [inter_eq_left.mpr ss]; exact (mem_filter.mp ha).2,
          by rw [sdiff_eq_empty_iff_subset.mpr ss,card_empty]; decide⟩
      have eq : small T E C = T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have ee : ∑ a ∈ T, (E a).card = T.card * 2 := by
        have heq : ∀ a ∈ T, (E a).card = 2 := by
          intro a ha
          rw [← eq] at ha
          exact (mem_filter.mp ha).2.1
        calc
          _ = ∑ _a ∈ T, 2 := sum_congr rfl heq
          _ = _ := by simp
      omega
    have ne : (C \ U).Nonempty := sdiff_nonempty.mpr (fun h => he (Subset.antisymm hs h))
    have h1 := mx (C \ U) sdiff_subset ne
    have hi : T \ covered R N (C \ U) ⊆ owns T E U := by
      intro a ha
      obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
      obtain ⟨hr,hc⟩ := mem_filter.mp ha
      have hs' : (E a \ U).card ≤ 1 := by
        have eq : E a \ U = N a ∩ (C \ U) := by ext; simp [E,and_assoc]
        rw [eq]
        by_contra! hf
        exact hna (mem_filter.mpr ⟨hr,hf⟩)
      have hp := card_sdiff_add_card_inter (E a) U
      change 2 ≤ (E a).card at hc
      refine mem_filter.mpr ⟨ha,?_,hs'⟩
      by_cases e : (E a).card = 2
      · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (E a ∩ U).card by omega)
        obtain ⟨hx,hy⟩ := mem_inter.mp hv
        rw [inter_eq_left.mpr (hcl a ha e v hx hy),e]
      · omega
    have hj := card_le_card hi
    rw [card_sdiff_of_subset (cov_mono R N sdiff_subset)] at hj
    rw [card_sdiff_of_subset hs] at h1
    have := card_le_card hs
    unfold T at hj ⊢
    omega
  obtain ⟨hc,hs⟩ := closed_count T E C h0 C Subset.rfl closed
  have ht : owns T E C = T := eq_of_subset_of_card_le (filter_subset _ _)
    ((show T.card ≤ C.card from bad C hC).trans hc)
  have hlt := hs (by omega) hne
  rw [ht] at hlt
  omega

end WoW389
#print axioms WoW389.incidence
