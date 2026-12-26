import Walk389
open Finset SimpleGraph
namespace WoW389.Route
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A U T : Finset V} {n : ℕ} {f : ℕ → V}

/-- No pair of rows belongs to two distinct columns of cross degree three. -/
def Thin (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ b ∈ Aᶜ, ∀ c ∈ Aᶜ, cnt G b A = 3 → cnt G c A = 3 →
    G.Adj b x → G.Adj b y → G.Adj c x → G.Adj c y → b = c

def pathRows (n : ℕ) (f : ℕ → V) := (range (n+1)).image f
def steps (n : ℕ) (g : ℕ → V) := (range n).image g
structure Choice (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (n : ℕ)
    (f g : ℕ → V) : Prop where
  onSide : ∀ i < n, g i ∈ Aᶜ
  left : ∀ i < n, G.Adj (g i) (f i)
  right : ∀ i < n, G.Adj (g i) (f (i+1))
  priority : ∀ i < n, ∀ b ∈ Aᶜ, cnt G b A = 3 → G.Adj b (f i) → G.Adj b (f (i+1)) → b = g i

variable (w : Short G A U T n f)
include w

theorem Short.choose (ht : Thin G A) : ∃ g, Choice G A n f g := by
  have ex : ∀ i, ∃ c, i < n → c ∈ Aᶜ ∧ G.Adj c (f i) ∧ G.Adj c (f (i+1)) ∧
      ∀ b ∈ Aᶜ, cnt G b A = 3 → G.Adj b (f i) → G.Adj b (f (i+1)) → b = c := by
    intro i
    by_cases hi : i < n
    · by_cases h : ∃ c ∈ Aᶜ, cnt G c A = 3 ∧ G.Adj c (f i) ∧ G.Adj c (f (i+1))
      · obtain ⟨c,hc,he,hx,hy⟩ := h
        have hne : f i ≠ f (i+1) := fun e => by have := w.distinct hi e; omega
        exact ⟨c,fun _ => ⟨hc,hx,hy,fun b hb h3 h1 h2 =>
          ht _ (w.inside _ hi.le) _ (w.inside _ hi) hne b hb c hc h3 he h1 h2 hx hy⟩⟩
      · obtain ⟨c,hc,hx,hy⟩ := w.step i hi
        exact ⟨c,fun _ => ⟨hc,hx,hy,fun b hb h3 h1 h2 =>
          False.elim (h ⟨b,hb,h3,h1,h2⟩)⟩⟩
    · exact ⟨f 0,fun h => False.elim (hi h)⟩
  choose g hg using ex
  exact ⟨g,fun i h => (hg i h).1,fun i h => (hg i h).2.1,
    fun i h => (hg i h).2.2.1,fun i h => (hg i h).2.2.2⟩

omit [DecidableRel G.Adj] in
theorem Short.size : (pathRows n f).card = n+1 := by
  unfold pathRows
  rw [card_image_of_injOn,card_range]
  intro i hi j hj h
  exact le_antisymm (w.distinct (Nat.le_of_lt_succ (mem_range.mp hi)) h.symm)
    (w.distinct (Nat.le_of_lt_succ (mem_range.mp hj)) h)

omit [DecidableRel G.Adj] in
theorem Short.sub : pathRows n f ⊆ A := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact w.inside _ (Nat.le_of_lt_succ (mem_range.mp hi))

variable {g : ℕ → V} (c : Choice G A n f g)
include c

theorem Short.safe {b : V} (hb : b ∈ Aᶜ) (hn : b ∉ steps n g) (hd : 3 ≤ cnt G b A) :
    2 ≤ cnt G b (A \ pathRows n f) := by
  let B := (range (n+1)).filter fun i => G.Adj b (f i)
  have cmp : cnt G b (pathRows n f) ≤ B.card := by
    have hs : (pathRows n f).filter (G.Adj b) ⊆ B.image f := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩
    exact (card_le_card hs).trans card_image_le
  have eq := cnt_sdiff G w.sub b
  by_cases he : B.Nonempty
  · let i := B.min' he
    have hi : i ∈ B := min'_mem _ _
    have hj : ∀ j ∈ B, j = i ∨ (j = i+1 ∧ 4 ≤ cnt G b A) := by
      intro j h
      have hl : i ≤ j := min'_le _ _ h
      have hu := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
      have step := w.jump hu (show Link G A (f i) (f j) from
        ⟨b,hb,(mem_filter.mp hi).2,(mem_filter.mp h).2⟩)
      by_cases hx : j = i
      · exact Or.inl hx
      have e : j = i+1 := by omega
      subst j
      refine Or.inr ⟨rfl,?_⟩
      by_contra! bad
      have he' := c.priority i hu b hb (by omega) (mem_filter.mp hi).2 (mem_filter.mp h).2
      exact hn (mem_image.mpr ⟨i,mem_range.mpr hu,he'.symm⟩)
    by_cases high : 4 ≤ cnt G b A
    · have hsub : B ⊆ {i,i+1} := by
        intro j h
        simp only [mem_insert,mem_singleton]
        have := hj j h
        tauto
      have hz := card_le_card hsub
      rw [card_pair (by omega : i ≠ i+1)] at hz
      omega
    · have hsub : B ⊆ {i} := fun j h =>
        mem_singleton.mpr ((hj j h).resolve_right (fun hh => high hh.2))
      have hz := card_le_card hsub
      rw [card_singleton] at hz
      omega
  · have hz := not_nonempty_iff_eq_empty.mp he
    rw [hz,card_empty] at cmp
    omega

end WoW389.Route
