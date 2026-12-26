import Local389
open Finset SimpleGraph
namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def seed (t : ℕ) (x : World V) := univ.filter fun v => t ≤ (x v).val
def shed (a : Tag) (x : World V) :=
  univ.filter fun v => x v = a ∧ permit G (a.val+1) v x
def repair (t : ℕ) (x : World V) :=
  univ.filter fun v => 3 ≤ G.degree v ∧ (x v).val < t ∧ hits t (G.neighborFinset v) x < 2

omit [DecidableEq V] in
theorem cnt_seed (u : V) (x : World V) (t : ℕ) :
    cnt G u (seed t x) = hits t (G.neighborFinset u) x := by
  unfold cnt seed hits
  rw [G.neighborFinset_eq_filter]
  congr 1
  ext v
  simp [and_comm]

theorem seed_rest (a : Tag) (x : World V) {S : Finset V}
    (hs : seed a.val x ⊆ S) : seed (a.val+1) x ⊆ S \ shed G a x := by
  intro v hv
  have h := (mem_filter.mp hv).2
  refine mem_sdiff.mpr ⟨hs (mem_filter.mpr ⟨mem_univ _, by omega⟩),?_⟩
  intro he
  have hh := (mem_filter.mp he).2.1
  rw [hh] at h
  omega

theorem shed_subset (a : Tag) (x : World V) {S : Finset V}
    (hs : seed a.val x ⊆ S) : shed G a x ⊆ S := by
  intro v hv
  apply hs
  exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hv).2.1]⟩

theorem protects (a : Tag) (x : World V) {S : Finset V}
    (hs : seed a.val x ⊆ S) (v : V) (hd : 3 ≤ G.degree v)
    (hh : v ∈ S ∨ 2 ≤ cnt G v S) :
    v ∈ S \ shed G a x ∨ 2 ≤ cnt G v (S \ shed G a x) := by
  have sub := seed_rest G a x hs
  by_cases hv : v ∈ shed G a x
  · have ho := (mem_filter.mp hv).2.2.1
    have h2 := Or.resolve_left ho (show ¬G.degree v ≤ 2 by omega)
    rw [← cnt_seed G v] at h2
    exact Or.inr (h2.trans (cnt_mono G v sub))
  rcases hh with he|he
  · exact Or.inl (mem_sdiff.mpr ⟨he,hv⟩)
  by_cases h : ∃ u ∈ shed G a x, G.Adj v u
  · obtain ⟨u,hu,hadj⟩ := h
    have hm : v ∈ highN G u :=
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,hd⟩
    rcases (mem_filter.mp hu).2.2.2 v hm with h1|h2
    · exact Or.inl (sub (mem_filter.mpr ⟨mem_univ _,h1⟩))
    have h3 : 2 ≤ hits (a.val+1) (G.neighborFinset v) x :=
      h2.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
    rw [← cnt_seed G v] at h3
    exact Or.inr (h3.trans (cnt_mono G v sub))
  refine Or.inr (he.trans (card_le_card ?_))
  intro u hu
  obtain ⟨hu,ha⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun hb => h ⟨u,hb,ha⟩⟩,ha⟩


theorem cost (x : World V) :
    gamma G + (shed G 41 x).card + (shed G 42 x).card ≤
    (seed 41 x).card + (low G).card + (repair G 41 x).card := by
  let A := seed 41 x
  let B := A \ shed G 41 x
  let C := B \ shed G 42 x
  have hA : seed (41 : Tag).val x ⊆ A := Subset.rfl
  have hB : seed (42 : Tag).val x ⊆ B := seed_rest G 41 x hA
  have hb : B.card + (shed G 41 x).card = A.card := by
    rw [show B = A \ shed G 41 x from rfl,card_sdiff_of_subset (shed_subset G 41 x hA)]
    exact Nat.sub_add_cancel (card_le_card (shed_subset G 41 x hA))
  have hc : C.card + (shed G 42 x).card = B.card := by
    rw [show C = B \ shed G 42 x from rfl,card_sdiff_of_subset (shed_subset G 42 x hB)]
    exact Nat.sub_add_cancel (card_le_card (shed_subset G 42 x hB))
  have hD : dominates G (C ∪ low G ∪ repair G 41 x) := by
    intro v hv
    have hv' : (v ∉ C ∧ v ∉ low G) ∧ v ∉ repair G 41 x := by simpa [and_assoc] using hv
    have hd : 3 ≤ G.degree v := by
      by_contra! h
      exact hv'.1.2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    have he : v ∈ A ∨ 2 ≤ cnt G v A := by
      by_cases h : 41 ≤ (x v).val
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
      · right
        unfold A
        rw [cnt_seed]
        by_contra! h'
        exact hv'.2 (mem_filter.mpr ⟨mem_univ _,hd,lt_of_not_ge h,h'⟩)
    have hf : v ∈ C ∨ 2 ≤ cnt G v C := protects G 42 x hB v hd (protects G 41 x hA v hd he)
    exact (hf.resolve_left hv'.1.1).trans (cnt_mono G v
      (fun _ h => mem_union_left _ (mem_union_left _ h)))
  have h := bound G hD
  have := card_union_le (C ∪ low G) (repair G 41 x)
  have := card_union_le C (low G)
  change _ ≤ A.card + _ + _
  omega

end WoW389
#print axioms WoW389.cost
