import Pick389
open Finset SimpleGraph
namespace WoW389.Route
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A U T : Finset V} {n : ℕ} {f : ℕ → V}

def Fed (G : SimpleGraph V) (U : Finset V) := ∀ x ∈ U, ∃ y ∈ U, G.Adj x y

theorem via_two {v x y : V} {S : Finset V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (h₁ : G.Adj v x) (h₂ : G.Adj v y) : 2 ≤ cnt G v S := by
  rw [← nbr_cnt]
  exact pair_hit (N := fun u => G.neighborFinset u) (x := v)
    ((G.mem_neighborFinset _ _).mpr h₁) ((G.mem_neighborFinset _ _).mpr h₂) hx hy hne

variable (w : Short G A U T n f)
include w

omit [DecidableRel G.Adj] in
theorem Short.begin_spare (hs : U ⊆ A) (hu : Fed G U) :
    ∃ y ∈ A \ pathRows n f, G.Adj (f 0) y := by
  obtain ⟨y,hy,h⟩ := hu _ w.start
  refine ⟨y,mem_sdiff.mpr ⟨hs hy,?_⟩,h⟩
  intro he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hh := w.first (Nat.le_of_lt_succ (mem_range.mp hi)) hy
  exact h.ne (by rw [hh])

omit [DecidableRel G.Adj] in
theorem Short.end_spare (hs : T ⊆ A) (ht : Fed G T) :
    ∃ y ∈ A \ pathRows n f, G.Adj (f n) y := by
  obtain ⟨y,hy,h⟩ := ht _ w.stop
  refine ⟨y,mem_sdiff.mpr ⟨hs hy,?_⟩,h⟩
  intro he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hh := w.last (Nat.le_of_lt_succ (mem_range.mp hi)) hy
  exact h.ne (by rw [hh])

variable {g : ℕ → V} (c : Choice G A n f g)
include c

theorem Short.inside_hit (hn : 0 < n)
    (h0 : ∃ y ∈ A \ pathRows n f, G.Adj (f 0) y)
    (he : ∃ y ∈ A \ pathRows n f, G.Adj (f n) y)
    {i : ℕ} (hi : i ≤ n) : 2 ≤ cnt G (f i) ((A \ pathRows n f) ∪ steps n g) := by
  have hsub : ∀ j < n, g j ∈ (A \ pathRows n f) ∪ steps n g :=
    fun j hj => mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  by_cases z : i = 0
  · subst i
    obtain ⟨y,hy,h⟩ := h0
    exact via_two (hsub 0 hn) (mem_union_left _ hy)
      (fun e => (mem_compl.mp (c.onSide 0 hn)) (e.symm ▸ (mem_sdiff.mp hy).1))
      (c.left 0 hn).symm h
  let j := i-1
  have ej : j+1 = i := by unfold j; omega
  have hj : j < n := by omega
  have hadj : G.Adj (g j) (f i) := by rw [← ej]; exact c.right j hj
  by_cases e : i = n
  · obtain ⟨y,hy,h⟩ := he
    rw [← e] at h
    exact via_two (hsub j hj) (mem_union_left _ hy)
      (fun eq => (mem_compl.mp (c.onSide j hj)) (eq.symm ▸ (mem_sdiff.mp hy).1)) hadj.symm h
  have hlt : i < n := by omega
  have hne : g j ≠ g i := by
    intro hh
    have link : Link G A (f j) (f (i+1)) :=
      ⟨g j,c.onSide j hj,c.left j hj,by rw [hh]; exact c.right i hlt⟩
    have := w.jump hlt link
    omega
  exact via_two (hsub j hj) (hsub i hlt) hne hadj.symm (c.left i hlt).symm

omit w c in
theorem switch (hc : Joined G A) (h : Thin G A) (hd : ∀ b ∈ Aᶜ, 3 ≤ cnt G b A)
    (hs : U ⊆ A) (hu : U.Nonempty) (hU : Fed G U)
    (hr : T ⊆ A) (ht : T.Nonempty) (hT : Fed G T)
    (he : Disjoint U T) : gamma G < A.card := by
  obtain ⟨n,f,w⟩ := shortest hc hs hu hr ht
  obtain ⟨g,c⟩ := w.choose h
  have hn : 0 < n := by
    by_contra! hz
    have eq : n = 0 := by omega
    subst n
    exact disjoint_left.mp he w.start w.stop
  have hh : dominates G ((A \ pathRows n f) ∪ steps n g) := by
    intro v hv
    by_cases ha : v ∈ A
    · have he' : v ∈ pathRows n f := by
        by_contra h'
        exact hv (mem_union_left _ (mem_sdiff.mpr ⟨ha,h'⟩))
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he'
      exact w.inside_hit c hn (w.begin_spare hs hU) (w.end_spare hr hT)
        (Nat.le_of_lt_succ (mem_range.mp hi))
    · have hb := mem_compl.mpr ha
      exact (w.safe c hb (fun h' => hv (mem_union_right _ h')) (hd _ hb)).trans
        (cnt_mono G _ subset_union_left)
  have hl := (bound G hh).trans (card_union_le _ _)
  rw [card_sdiff_of_subset w.sub,w.size] at hl
  have hcnt : (steps n g).card ≤ n := card_image_le.trans (card_range n).le
  have hlt := card_le_card w.sub
  rw [w.size] at hlt
  omega

end WoW389.Route
#print axioms WoW389.Route.switch
