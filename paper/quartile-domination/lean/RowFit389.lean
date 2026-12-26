import Lookup389
import Overlap389

/-! Matching the finite lookup to the classes of an actual graph. -/
open Finset SimpleGraph
namespace WoW389.Probe.Frame
open Pri.Arith Shape

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {E : Frame V}

theorem blank_fit (he : Ready G E) (hr : E.r=0) :
    E.Fit G (blank (Fintype.card V) (low G).card) := by
  have h := space_eq he (E.tiles_fit G)
  have hr' : (E.tiles G).r=0 := hr
  rw [width,hr',forced,(E.tiles_fit G).a,(E.tiles_fit G).n] at h
  norm_num [acc] at h
  refine ⟨rfl,rfl,hr.symm,fun j hj => False.elim (Nat.not_lt_zero j hj),?_⟩
  intro j hj
  have hj' : j<1 := hj
  obtain rfl : j=0 := by omega
  change Fintype.card V - min (low G).card 2 = (E.tiles G).size 0
  omega

def pairDim (G : SimpleGraph V) [DecidableRel G.Adj] (E : Frame V) :=
  pair (Fintype.card V) (low G).card (edge G (E.y 0) (E.y 1))
    (shared G E.force (E.y 0) (E.y 1)) (cnt G (E.y 0) E.force) (cnt G (E.y 1) E.force)

theorem pair_fit (he : Ready G E) (hr : E.r=2) :
    E.Fit G (pairDim G E) := by
  refine ⟨rfl,rfl,hr.symm,?_,?_⟩
  · intro j hj
    have ht : j<2 := hj
    obtain rfl|rfl : j=0 ∨ j=1 := by omega
    · simp [pairDim,pair,tag_two hr,edge_self]
    · simp [pairDim,pair,tag_two hr,edge_self,edge_symm G (E.y 1) (E.y 0)]
  intro j hj
  have ht : j<4 := hj
  have hh := roots_two he hr
  dsimp only at hh
  change (pairDim G E).size j = (E.tiles G).size j
  obtain rfl|rfl|rfl|rfl : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  all_goals norm_num [pairDim,pair]; omega

def trioDim (G : SimpleGraph V) [DecidableRel G.Adj] (E : Frame V) :=
  trio (Fintype.card V) (low G).card (edge G (E.y 0) (E.y 1))
    (shared G E.force (E.y 0) (E.y 1)) (edge G (E.y 0) (E.y 2)) (edge G (E.y 1) (E.y 2))
    ((E.tiles G).size 5) ((E.tiles G).size 6) ((E.tiles G).size 7) (cnt G (E.y 2) E.force)

theorem trio_fit (he : Ready G E) (hr : E.r=3)
    (hu : cnt G (E.y 0) E.force = 0) (hv : cnt G (E.y 1) E.force = 0) :
    E.Fit G (trioDim G E) := by
  refine ⟨rfl,rfl,hr.symm,?_,?_⟩
  · intro j hj
    have ht : j<3 := hj
    obtain rfl|rfl|rfl : j=0 ∨ j=1 ∨ j=2 := by omega
    · simp [trioDim,trio,tag_three hr,edge_self]
    · simp [trioDim,trio,tag_three hr,edge_self,edge_symm G (E.y 1) (E.y 0)]
    · simp [trioDim,trio,tag_three hr,edge_self,edge_symm G (E.y 2) (E.y 0),
        edge_symm G (E.y 2) (E.y 1)]
  intro j hj
  have ht : j<8 := hj
  have hh := roots_three he hr hu hv
  dsimp only at hh
  change (trioDim G E).size j = (E.tiles G).size j
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  all_goals norm_num [trioDim,trio]
  all_goals omega

#print axioms blank_fit
#print axioms pair_fit
#print axioms trio_fit
end WoW389.Probe.Frame
