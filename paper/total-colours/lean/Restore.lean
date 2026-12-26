import Assign
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable {G : SimpleGraph V} {p : V → ℕ}
local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G
variable {P W Q : Finset V} {u v w x y z : V}

lemma restore (hs : StateCut G p P W) (hc : GoodCut G p) (h : Forced G p P W u v w)
    {J : V → Finset V} (hj : PartialPlan G p (rest P u v) (insert w W) J) :
    ∃ L, PartialPlan G p P W L := by
  let L (i : V) := if i=w then ({u} : Finset V) else J i
  have le (i : V) : J i ⊆ L i := by
    intro x hx
    have hn := (hj.valid i x hx).2.2.2
    simpa only [L,ite_eq_right (show i ≠ w from fun h => hn (mem_insert.mpr (.inl h)))] using hx
  have hw := (hs.wide hc h.left h.busy).2
  have hu : ∃ i, u ∈ L i := ⟨w,by simp [L]⟩
  refine ⟨L,?_,?_,?_,?_⟩
  · intro i j he
    by_cases hi : i=w
    · subst i
      simp only [L,ite_true,mem_singleton] at he
      subst j
      obtain ⟨he,hf,ht⟩ := pointed_data h.left
      exact ⟨hs.zero hc h.left.1 he,he.symm,hf,ht⟩
    obtain ⟨h1,h2,h3,h4⟩ := hj.valid i j (by simpa [L,hi] using he)
    exact ⟨h1,h2,h3,fun g => h4 (mem_insert_of_mem g)⟩
  · intro i hi
    by_cases hi' : i=w
    · simp [L,hi']
    simpa [L,hi'] using hj.one _ hi
  · intro i j he hi hj'
    have ni : i ≠ w := fun h' => by subst i;have := hi.2;omega
    have nj : j ≠ w := fun h' => by subst j;have := hj'.2;omega
    simpa only [L,ite_eq_right ni,ite_eq_right nj] using hj.separate i j he hi hj'
  intro x y he hx hy
  by_cases hxu : x=u
  · exact .inl (hxu.symm ▸ hu)
  by_cases hxv : x=v
  · subst x
    rw [sole (hc.small v (hs.one h.right.1)) he h.edge.symm]
    exact .inr hu
  have hr : x ∈ rest P u v := mem_filter.mpr ⟨hx,hxu,hxv⟩
  rcases hj.cover _ _ he hr (rest_mate hs hc h hr he hy) with ⟨i,hi⟩|⟨i,hi⟩
  · exact .inl ⟨i,le _ hi⟩
  exact .inr ⟨i,le _ hi⟩

theorem solve_state {P W : Finset V} (hs : StateCut G p P W) (hc : GoodCut G p) (ho : Optimal G p) :
    ∃ J, PartialPlan G p P W J := by
  by_cases h : ∃ u v w, Forced G p P W u v w
  · obtain ⟨u,v,w,hf⟩ := h
    obtain ⟨J,hj⟩ := solve_state (advance hs hc ho hf) hc ho
    exact restore hs hc hf hj
  exact terminal hs hc (fun i j k he => h ⟨i,j,k,he⟩)
termination_by P.card
decreasing_by exact hf.shorter

#print axioms restore
#print axioms solve_state
end
end ClackyTLIR.Split
