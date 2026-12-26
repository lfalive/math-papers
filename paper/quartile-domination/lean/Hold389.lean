import Places389

/-! An omitted vertex gets the required neighbours from retained groups
and, if appropriate, the vertex added by its own component. -/
open Finset SimpleGraph
namespace WoW389.Anchor
noncomputable section
open Pri WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V) (v : V) {W : Finset (Finset V)} {C : Finset V}

def survive (W : Finset (Finset V)) := (places G X v).filter fun u => part G X u ∉ W

theorem kept_total (hv : v ∉ finalSet G X W) :
    (survive G X v W).card + rbit G X v ≤ cnt G v (finalSet G X W) := by
  let D := (finalSet G X W).filter (G.Adj v)
  have hs : survive G X v W ⊆ D := by
    intro u hu
    obtain ⟨h0,h⟩ := mem_filter.mp hu
    obtain ⟨hu,he⟩ := mem_filter.mp (places_sub G X v h0)
    exact mem_filter.mpr ⟨kept G X hu h,he⟩
  by_cases h : rbit G X v=0
  · rw [h,add_zero]
    exact card_le_card hs
  have hx : v ∈ X := by by_contra hz; exact h (by simp [rbit,hz])
  have hp : 2 ≤ (part G X v).card := by
    by_contra he
    exact h (by simp [rbit,hx,rn,he])
  obtain ⟨e,he,ha⟩ := incident G X (mem_image_of_mem _ hx) hp (part_self G X hx)
  have hd : e ∈ D := mem_filter.mpr ⟨patched G X (removed G X hv hx) he,ha⟩
  have hn : e ∉ survive G X v W := fun hh =>
    (is_link G X (mem_filter.mp he).1).1
      (mem_filter.mp (places_sub G X v (mem_filter.mp hh).1)).1
  have hc := card_le_card (insert_subset hd hs)
  rw [card_insert_of_notMem hn] at hc
  simpa only [D,cnt,rbit,hx,↓reduceIte,rn,hp] using hc

theorem blocked_stay (hw : W ⊆ move G X) : blocked G X v ⊆ survive G X v W := by
  intro x hx
  obtain ⟨h,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,fun hc => hh (hw hc)⟩

theorem survive_sub {j : ℕ} (hc : C ∈ copies G X v j) (hn : C ∉ W) (hw : W ⊆ move G X) :
    (blocked G X v).card + j ≤ (survive G X v W).card := by
  have hm := (mem_filter.mp hc).1
  have he : observe G X v C ⊆ survive G X v W := by
    intro x hx
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,by rwa [hx]⟩
  have hd : Disjoint (blocked G X v) (observe G X v C) := by
    refine disjoint_left.mpr fun x hx hy => (mem_filter.mp hx).2 ?_
    rwa [(mem_filter.mp hy).2]
  rw [← (mem_filter.mp hc).2.2,← card_union_of_disjoint hd]
  exact card_le_card (union_subset (blocked_stay G X v hw) he)

theorem enough_here (hw : W ⊆ move G X) (hv : v ∉ finalSet G X W)
    (h : (view G X v).row.Enough W) :
    2 ≤ cnt G v (finalSet G X W) := by
  have he := kept_total G X v hv
  change (1 ≤ _ ∨ 2 ≤ _) at h
  rcases h with h|h
  · obtain ⟨C,hc⟩ := card_pos.mp h
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
    change C ∈ own G X v ∪ copies G X v 2 ∪
      (if quota G X v=0 then ∅ else copies G X v 1) at hc
    rcases mem_union.mp hc with h0|h0
    · rcases mem_union.mp h0 with h1|h1
      · have hx : v ∈ X := by by_contra hh; simp [own,hh] at h1
        have hh : C = part G X v := by simpa [own,hx] using h1
        exact (hn (hh ▸ removed G X hv hx)).elim
      · have := survive_sub G X v h1 hn hw
        omega
    · split at h0
      · simp at h0
      next hq =>
        have := survive_sub G X v h0 hn hw
        unfold quota at hq
        omega
  · have hs : (view G X v).row.weak \ W ⊆ (survive G X v W).image (part G X) := by
      intro C hc
      obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
      change C ∈ (if quota G X v=0 then Row.many (copies G X v 1) else ∅) at hc
      split at hc
      next =>
        have h1 := (mem_filter.mp (Row.many_sub _ hc)).2.2
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (observe G X v C).card by omega)
        obtain ⟨hp,hx⟩ := mem_filter.mp hx
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hp,by rwa [hx]⟩,hx⟩
      · simp at hc
    exact h.trans (((card_le_card hs).trans card_image_le).trans ((Nat.le_add_right _ _).trans he))

theorem supported (hw : W ⊆ move G X)
    (h0 : ∀ u ∈ needed G X, (view G X u).row.Enough W) : dominates G (finalSet G X W) := by
  intro u hu
  by_contra! h
  have hr : u ∈ WoW389.Tree.rows G X := by
    by_contra hn
    exact h.not_ge (outside_row G X (hw.trans (filter_subset _ _)) hu hn)
  have ha := card_le_card (blocked_stay G X u hw)
  have hc := kept_total G X u hu
  have hs : u ∈ needed G X := by
    refine mem_filter.mpr ⟨hr,?_,?_⟩
    · by_cases hx : u ∈ X
      · exact Or.inr (hw (removed G X hu hx))
      · exact Or.inl hx
    · unfold quota
      omega
  exact h.not_ge (enough_here G X u hw hu (h0 u hs))

#print axioms supported
end
end WoW389.Anchor
