import HyperMatch389
open Finset
namespace WoW389.Pack
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {J : Finset X} {P D : Finset Y} {N : Y → Finset X} {k b : ℕ}

noncomputable def fans (P D : Finset Y) (N : Y → Finset X) (e : Y) : Finset Y := by
  classical
  exact P.filter (fun f => ∃ x ∈ N e, ∃ u, u ∉ reached D N ∧ N f = {x,u})

variable (m : Largest P D N)
include m

theorem Largest.residual {e : Y} (he : e ∈ D) {x u : X} (hx : x ∈ N e)
    (hu : u ∉ reached D N) : Disjoint ({x,u} : Finset X) (reached (D.erase e) N) := by
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨a,ha,hya⟩ := mem_biUnion.mp hy'
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rcases mem_insert.mp hy with rfl|hy
  · exact disjoint_left.mp (m.matchD _ ha _ he hne) hya hx
  · rw [mem_singleton] at hy
    subst y
    exact hu (mem_biUnion.mpr ⟨a,ha,hya⟩)

theorem Largest.coincide {e f g : Y} (he : e ∈ D) (hf : f ∈ P) (hg : g ∈ P)
    {x u y v : X} (hx : x ∈ N e) (hy : y ∈ N e) (hu : u ∉ reached D N)
    (hv : v ∉ reached D N) (h1 : N f = {x,u}) (h2 : N g = {y,v}) :
    x = y ∨ u = v := by
  have hux : x ∈ reached D N := mem_biUnion.mpr ⟨e,he,hx⟩
  have huy : y ∈ reached D N := mem_biUnion.mpr ⟨e,he,hy⟩
  by_contra! bad
  apply m.no_two he hf hg (by rw [h1]; exact m.residual he hx hu)
    (by rw [h2]; exact m.residual he hy hv)
  rw [h1,h2]
  refine disjoint_left.mpr fun w hw hw' => ?_
  simp only [mem_insert,mem_singleton] at hw hw'
  have h1 : x ≠ v := fun h => hv (h ▸ hux)
  have h2 : y ≠ u := fun h => hu (h ▸ huy)
  rcases hw with rfl|rfl <;> rcases hw' with rfl|rfl <;> simp_all only [ne_eq,not_true_eq_false]

theorem Largest.fan_bound (hk : ∀ x, (meet P N x).card ≤ k) {e : Y} (he : e ∈ D) :
    (fans P D N e).card ≤ k := by
  classical
  by_cases hn : (fans P D N e).Nonempty
  · obtain ⟨f,hf⟩ := hn
    obtain ⟨hf,x,hx,u,hu,hf'⟩ := mem_filter.mp hf
    by_cases hall : ∀ g ∈ fans P D N e, x ∈ N g
    · have hs : fans P D N e ⊆ meet P N x :=
        fun g hg => mem_filter.mpr ⟨(mem_filter.mp hg).1,hall g hg⟩
      exact (card_le_card hs).trans (hk x)
    push Not at hall
    obtain ⟨g,hg,hxg⟩ := hall
    obtain ⟨hg,y,hy,v,hv,hg'⟩ := mem_filter.mp hg
    have hxy : x ≠ y := fun eq => hxg (by rw [hg',eq]; simp)
    have eq := (m.coincide he hf hg hx hy hu hv hf' hg').resolve_left hxy
    subst v
    apply le_trans _ (hk u)
    apply card_le_card
    intro a ha
    obtain ⟨ha,z,hz,w,hw,ha'⟩ := mem_filter.mp ha
    have h1 := m.coincide he hf ha hx hz hu hw hf' ha'
    have h2 := m.coincide he hg ha hy hz hu hw hg' ha'
    have hh : u = w := by
      by_contra bad
      exact hxy ((h1.resolve_right bad).trans (h2.resolve_right bad).symm)
    exact mem_filter.mpr ⟨ha,by rw [ha',hh]; simp⟩
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; omega

end WoW389.Pack
