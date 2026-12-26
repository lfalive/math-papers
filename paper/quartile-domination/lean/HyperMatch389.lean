import Split389
open Finset
namespace WoW389.Pack
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {J : Finset X} {P D : Finset Y} {N : Y → Finset X} {k b : ℕ}

/-- Finite family of pairs. Distinct indices may have equal endpoints. -/
def matching (D : Finset Y) (N : Y → Finset X) :=
  ∀ e ∈ D, ∀ f ∈ D, e ≠ f → Disjoint (N e) (N f)
def reached (D : Finset Y) (N : Y → Finset X) := D.biUnion N

structure Largest (P D : Finset Y) (N : Y → Finset X) : Prop where
  sub : D ⊆ P
  pairs : ∀ e ∈ P, (N e).card = 2
  matchD : matching D N
  best : ∀ H ⊆ P, matching H N → H.card ≤ D.card

variable (m : Largest P D N)

omit [DecidableEq X] [DecidableEq Y] in
theorem find_largest (P : Finset Y) (N : Y → Finset X)
    (h : ∀ e ∈ P, (N e).card = 2) : ∃ D, Largest P D N := by
  classical
  let U := P.powerset.filter (fun Q => matching Q N)
  have he : ∅ ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [matching]⟩
  obtain ⟨D,hd,hmax⟩ := exists_max_image U card ⟨_,he⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hd
  exact ⟨D,mem_powerset.mp h1,h,h2,fun H hH hm => hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hH,hm⟩)⟩

theorem add_match {e : Y} (h : matching D N) (hs : Disjoint (N e) (reached D N)) :
    matching (insert e D) N := by
  intro x hx y hy hn
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · exact False.elim (hn rfl)
  · exact hs.mono_right (subset_biUnion_of_mem N hy')
  · exact (hs.mono_right (subset_biUnion_of_mem N hx')).symm
  · exact h _ hx' _ hy' hn

include m

omit [DecidableEq Y] in
theorem Largest.size : (reached D N).card = 2*D.card := by
  unfold reached
  rw [card_biUnion]
  · calc
      _ = ∑ _ ∈ D, 2 := sum_congr rfl fun e he => m.pairs _ (m.sub he)
      _ = _ := by simp [mul_comm]
  · exact fun _ h1 _ h2 h3 => m.matchD _ h1 _ h2 h3

theorem Largest.touch {e : Y} (he : e ∈ P) :
    ∃ x ∈ N e, x ∈ reached D N := by
  by_contra! hh
  have dis := disjoint_left.mpr hh
  have ht := m.best _ (insert_subset he m.sub) (add_match m.matchD dis)
  have hn : e ∉ D := by
    intro hd
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (N e).card by rw [m.pairs e he]; decide)
    exact hh x hx (mem_biUnion.mpr ⟨e,hd,hx⟩)
  rw [card_insert_of_notMem hn] at ht
  omega

theorem Largest.no_two {e f g : Y} (he : e ∈ D) (hf : f ∈ P) (hg : g ∈ P)
    (h1 : Disjoint (N f) (reached (D.erase e) N))
    (h2 : Disjoint (N g) (reached (D.erase e) N)) :
    ¬Disjoint (N f) (N g) := by
  intro dis
  have mm : matching (D.erase e) N :=
    fun _ ha _ hb => m.matchD _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2
  have hh : Disjoint (N f) (reached (insert g (D.erase e)) N) := by
    rw [reached,biUnion_insert]
    exact disjoint_union_right.mpr ⟨dis,h1⟩
  have ht := m.best _ (insert_subset hf (insert_subset hg ((erase_subset _ _).trans m.sub)))
    (add_match (add_match mm h2) hh)
  have hn : ∀ (H : Finset Y) (x : Y), x ∈ P → Disjoint (N x) (reached H N) → x ∉ H := by
    intro H x hx hd hx'
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (N x).card by rw [m.pairs x hx]; decide)
    exact disjoint_left.mp hd hu (mem_biUnion.mpr ⟨x,hx',hu⟩)
  rw [card_insert_of_notMem (hn _ _ hf hh),card_insert_of_notMem (hn _ _ hg h2),
      card_erase_of_mem he] at ht
  have := card_pos.mpr (show D.Nonempty from ⟨_,he⟩)
  omega

end WoW389.Pack
