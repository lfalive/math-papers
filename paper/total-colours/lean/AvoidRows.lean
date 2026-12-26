import MoveDefect
namespace SignedRows
open Finset
noncomputable section
variable {I E : Type*} [Fintype E]

def privateAt (a : I → E → ℤ) (s : Finset I) (i : I) : Prop :=
  ∃ e, a i e ≠ 0 ∧ ∀ j ∈ s, i ≠ j → a j e = 0

theorem solve_private [DecidableEq I] {a : I → E → ℤ} {b : I → ℤ}
    {t : Finset I} {r : I} (hr : r ∉ t) (ht : solves a b t)
    (hp : privateAt a (insert r t) r) : solves a b (insert r t) := by
  classical
  obtain ⟨x,hx⟩ := ht
  obtain ⟨e,he,hu⟩ := hp
  by_cases h : val a x r = b r
  · refine ⟨flip x e,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [←h]; exact flip_in x he
    · rw [flip_out x (hu j (mem_insert_of_mem hj) (by rintro rfl;contradiction))]
      exact hx j hj
  · refine ⟨x,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact h
    · exact hx j hj

/-- Every finite family of integral affine inequalities, each forbidding
one value and having three nonzero coefficients or a private column, can be
satisfied on the Boolean cube if a variable is in at most two rows. -/
theorem avoid_private (a : I → E → ℤ) (b : I → ℤ) (s : Finset I)
    (hs : sparse a s) (hh : ∀ i ∈ s, enough a i ∨ privateAt a s i) : solves a b s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have sub (u : Finset I) (hu : u ⊂ s) : solves a b u :=
      ih u hu (fun i hi j hj k hk => hs i (hu.1 hi) j (hu.1 hj) k (hu.1 hk))
        (fun i hi => by
          rcases hh i (hu.1 hi) with h|⟨e,he,h⟩
          · exact Or.inl h
          · exact Or.inr ⟨e,he,fun j hj => h j (hu.1 hj)⟩)
    rcases s.eq_empty_or_nonempty with he|⟨w,hw⟩
    · subst s;exact ⟨fun _ => false,by simp⟩
    let C := s.powerset.filter (fun t => t ⊂ s ∧ connected a t)
    have hC : C.Nonempty := by
      refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
        ⟨empty_subset _,fun h => notMem_empty _ (h hw)⟩,?_⟩⟩
      intro P _ _ j hj
      exact False.elim (notMem_empty _ hj)
    obtain ⟨t,ht,hmax⟩ := exists_max_image C Finset.card hC
    obtain ⟨hts,hc⟩ := (mem_filter.mp ht).2
    have htgood := sub t hts
    have close (r : I) (hr : r ∈ s) (hn : r ∉ t) (heq : insert r t = s) : solves a b s := by
      have hsr : sparse a (insert r t) := heq.symm ▸ hs
      rw [←heq]
      rcases hh r hr with h|h
      · exact repair_root hn hsr hc htgood h
      · exact solve_private hn htgood (by rw [heq];exact h)
    by_cases he : ∃ r ∈ s, r ∉ t ∧ insert r t = s
    · obtain ⟨r,hr,hn,h'⟩ := he
      exact close r hr hn h'
    have grow (r : I) (hr : r ∈ s) (hn : r ∉ t) (hc' : connected a (insert r t)) : False := by
      have hsub : insert r t ⊆ s := insert_subset hr hts.1
      have hlt : insert r t ⊂ s :=
        ⟨hsub, fun h => he ⟨r,hr,hn,Subset.antisymm hsub h⟩⟩
      have h := hmax (insert r t) (mem_filter.mpr ⟨mem_powerset.mpr hsub,hlt,hc'⟩)
      rw [card_insert_of_notMem hn] at h
      omega
    have htne : t.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      apply grow w hw (by simp [h])
      subst t
      intro P hP _ j hj
      obtain ⟨i,hi,pi⟩ := hP
      have hij : i = j := by simp at hi hj;exact hi.trans hj.symm
      exact hij ▸ pi
    obtain ⟨i,hi⟩ := htne
    have hlt : s \ t ⊂ s := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hts.1 hi))).2 hi⟩
    have sep (x : I) (hx : x ∈ t) (y : I) (hy : y ∈ s \ t) (hl : linked a x y) : False :=
      grow y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 (connected_insert hc hx hl)
    have good := solves_union htgood (sub _ hlt) sep
    rw [union_sdiff_of_subset hts.1] at good
    exact good

theorem avoid (a : I → E → ℤ) (b : I → ℤ) (s : Finset I)
    (hs : sparse a s) (hh : ∀ i ∈ s, enough a i) : solves a b s :=
  avoid_private a b s hs fun i hi => Or.inl (hh i hi)

#print axioms avoid_private
#print axioms avoid
end
end SignedRows
