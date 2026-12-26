import Near389
open Finset SimpleGraph
namespace WoW389.Route
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A U T : Finset V} {n : ℕ} {f : ℕ → V}

/-- Two rows have a common opposite neighbour. -/
def Link (G : SimpleGraph V) (A : Finset V) (x y : V) :=
  ∃ b ∈ Aᶜ, G.Adj b x ∧ G.Adj b y

structure Walk (G : SimpleGraph V) (A U : Finset V) (n : ℕ) (f : ℕ → V) : Prop where
  start : f 0 ∈ U
  inside : ∀ i ≤ n, f i ∈ A
  step : ∀ i < n, Link G A (f i) (f (i+1))

def Joined (G : SimpleGraph V) (A : Finset V) :=
  ∀ X ⊆ A, X.Nonempty → X ≠ A → ∃ x ∈ X, ∃ y ∈ A \ X, Link G A x y

structure Short (G : SimpleGraph V) (A U T : Finset V) (n : ℕ) (f : ℕ → V) : Prop extends
    Walk G A U n f where
  stop : f n ∈ T
  best : ∀ (m : ℕ) (g : ℕ → V), Walk G A U m g → g m ∈ T → n ≤ m

omit [DecidableRel G.Adj] in
theorem reach (hc : Joined G A) (hu : U ⊆ A) (h : U.Nonempty) {z : V} (hz : z ∈ A) :
    ∃ n f, Walk G A U n f ∧ f n = z := by
  classical
  let R := fun x => ∃ n f, Walk G A U n f ∧ f n = x
  let X := A.filter R
  have hr : X = A := by
    by_contra hm
    obtain ⟨u,hu'⟩ := h
    have he : u ∈ X := mem_filter.mpr ⟨hu hu',0,fun _ => u,⟨hu',fun _ _ => hu hu',
      fun _ hn => False.elim (by omega)⟩,rfl⟩
    obtain ⟨x,hx,y,hy,hl⟩ := hc X (filter_subset _ _) ⟨u,he⟩ hm
    obtain ⟨n,f,hf,hfx⟩ := (mem_filter.mp hx).2
    obtain ⟨hya,hny⟩ := mem_sdiff.mp hy
    apply hny
    let g := fun i => if i ≤ n then f i else y
    refine mem_filter.mpr ⟨hya,n+1,g,⟨by simpa [g] using hf.start,?_,?_⟩,by simp [g]⟩
    · intro i _
      unfold g
      split
      · exact hf.inside _ (by omega)
      · exact hya
    · intro i hi
      by_cases e : i = n
      · subst i
        simpa [g,hfx] using hl
      · simpa [g,show i ≤ n by omega,show i+1 ≤ n by omega] using hf.step i (by omega)
  exact (mem_filter.mp (show z ∈ X from hr.symm ▸ hz)).2

omit [DecidableRel G.Adj] in
theorem shortest (hc : Joined G A) (hu : U ⊆ A) (h : U.Nonempty)
    (ht : T ⊆ A) (he : T.Nonempty) :
    ∃ n f, Short G A U T n f := by
  classical
  obtain ⟨z,hz⟩ := he
  obtain ⟨n,f,hf,hz'⟩ := reach hc hu h (ht hz)
  have ex : ∃ n, ∃ f, Walk G A U n f ∧ f n ∈ T := ⟨n,f,hf,hz'.symm ▸ hz⟩
  obtain ⟨g,hg,he'⟩ := Nat.find_spec ex
  exact ⟨_,g,hg,he',fun m h hm hs => Nat.find_min' ex ⟨h,hm,hs⟩⟩

variable (w : Short G A U T n f)
include w

omit [DecidableRel G.Adj] in
theorem Short.last {i : ℕ} (hi : i ≤ n) (ht : f i ∈ T) : i = n :=
  le_antisymm hi (w.best i f ⟨w.start,fun j h => w.inside j (by omega),
    fun j h => w.step j (by omega)⟩ ht)

omit [DecidableRel G.Adj] in
theorem Short.first {i : ℕ} (hi : i ≤ n) (ht : f i ∈ U) : i = 0 := by
  have le := w.best (n-i) (fun j => f (i+j))
    ⟨by simpa using ht,fun j h => w.inside _ (by omega),fun j h => w.step (i+j) (by omega)⟩
    (by simpa only [Nat.add_sub_of_le hi] using w.stop)
  omega

omit [DecidableRel G.Adj] in
theorem Short.jump {i j : ℕ} (hj : j ≤ n) (h : Link G A (f i) (f j)) : j ≤ i+1 := by
  by_contra! hn
  let g := fun k => if k ≤ i then f k else f (k+(j-(i+1)))
  have hwalk : Walk G A U (n-(j-(i+1))) g := by
    refine ⟨by simpa [g] using w.start,?_,?_⟩
    · intro k hk
      unfold g
      split <;> exact w.inside _ (by omega)
    · intro k hk
      rcases lt_trichotomy k i with lt|eq|gt
      · simpa only [g,ite_eq_left lt.le,ite_eq_left (show k+1 ≤ i by omega)] using
          w.step k (by omega)
      · subst k
        simpa [g,show i+1+(j-(i+1)) = j by omega] using h
      · simpa only [g,ite_eq_right (show ¬ k ≤ i by omega),ite_eq_right (show ¬ k+1 ≤ i by omega),
          show k+1+(j-(i+1)) = k+(j-(i+1))+1 by omega] using w.step (k+(j-(i+1))) (by omega)
  have he : g (n-(j-(i+1))) = f n := by
    simp [g,show ¬ n-(j-(i+1)) ≤ i by omega,show n-(j-(i+1))+(j-(i+1)) = n by omega]
  have := w.best _ _ hwalk (he.symm ▸ w.stop)
  omega

omit [DecidableRel G.Adj] in
theorem Short.distinct {i j : ℕ} (hj : j ≤ n) (h : f i = f j) : j ≤ i := by
  by_cases he : j = n
  · subst j
    by_contra! hh
    have := w.last hh.le (show f i ∈ T by rw [h]; exact w.stop)
    omega
  have hl := w.step j (by omega)
  rw [← h] at hl
  have := w.jump (by omega : j+1 ≤ n) hl
  omega

end WoW389.Route
