import RawBase
namespace ClackyTLIR
open SimpleGraph Finset
noncomputable section
set_option maxHeartbeats 4500000
variable {V : Type*} [Fintype V] [DecidableEq V]
-- MaxCutLocalHalf.lean
def cutPairs (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool) : Finset (V×V) :=
  univ.filter (fun e=>H.Adj e.1 e.2 ∧ p e.1≠p e.2)

def cutNeighbors (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool) (v : V) : Finset V :=
  (H.neighborFinset v).filter (fun w=>p v≠p w)

def cutAway (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool) (v : V) : Finset (V×V) :=
  univ.filter (fun e=>H.Adj e.1 e.2 ∧ p e.1≠p e.2 ∧ e.1≠v ∧ e.2≠v)

/-- Directed cut edge count splits into unaffected edges and two copies of
the cut neighborhood of a fixed vertex. -/
theorem cutPairsDecompose (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool) (v : V) :
    (cutPairs H p).card=(cutAway H p v).card+2*(cutNeighbors H p v).card := by
  classical
  let A:=cutAway H p v
  let e : V ↪ V×V:=⟨fun w=>(v,w),fun _ _ h=>congrArg Prod.snd h⟩
  let f : V ↪ V×V:=⟨fun w=>(w,v),fun _ _ h=>congrArg Prod.fst h⟩
  let B:=(cutNeighbors H p v).map e
  let C:=(cutNeighbors H p v).map f
  have hAB:Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w,_,rfl⟩:=mem_map.mp hz'
    exact (mem_filter.mp hz).2.2.2.1 rfl
  have hAC:Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w,_,rfl⟩:=mem_map.mp hz'
    exact (mem_filter.mp hz).2.2.2.2 rfl
  have hBC:Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w,hw,rfl⟩:=mem_map.mp hz
    obtain ⟨u,_,he⟩:=mem_map.mp hz'
    have hh:w=v:= (congrArg Prod.snd he).symm
    exact (mem_filter.mp hw).2 (congrArg p hh.symm)
  have hdis : Disjoint (A∪B) C:=disjoint_union_left.mpr ⟨hAC,hBC⟩
  have he : cutPairs H p=A∪B∪C := by
    ext z
    rcases z with ⟨x,y⟩
    constructor
    · intro hz
      have hh:=(mem_filter.mp hz).2
      by_cases hx:x=v
      · subst x
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_map.mpr
          ⟨y,mem_filter.mpr ⟨(H.mem_neighborFinset v y).mpr hh.1,hh.2⟩,rfl⟩))))
      · by_cases hy:y=v
        · subst y
          exact mem_union.mpr (Or.inr (mem_map.mpr
            ⟨x,mem_filter.mpr ⟨(H.mem_neighborFinset v x).mpr hh.1.symm,Ne.symm hh.2⟩,rfl⟩))
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
            (mem_filter.mpr ⟨mem_univ _,hh.1,hh.2,hx,hy⟩))))
    · intro hz
      rcases mem_union.mp hz with hz|hz
      · rcases mem_union.mp hz with hz|hz
        · have hh:=(mem_filter.mp hz).2
          exact mem_filter.mpr ⟨mem_univ _,hh.1,hh.2.1⟩
        · obtain ⟨w,hw,he⟩:=mem_map.mp hz
          change (v,w)=(x,y) at he
          obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
          have hh:=mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_univ _,(H.mem_neighborFinset v w).mp hh.1,hh.2⟩
      · obtain ⟨w,hw,he⟩:=mem_map.mp hz
        change (w,v)=(x,y) at he
        obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
        have hh:=mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_univ _,((H.mem_neighborFinset v w).mp hh.1).symm,Ne.symm hh.2⟩
  rw [he,card_union_of_disjoint hdis,card_union_of_disjoint hAB]
  change A.card+((cutNeighbors H p v).map e).card+((cutNeighbors H p v).map f).card=_
  rw [card_map,card_map]
  dsimp [A]
  omega

-- MaxCutDegreeTwo.lean
def sameNeighbors (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool) (v : V) : Finset V :=
  (H.neighborFinset v).filter (fun w=>p v=p w)

omit [DecidableEq V] in
theorem sameCutDegree (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool) (v : V) :
    (sameNeighbors H p v).card+(cutNeighbors H p v).card=H.degree v := by
  classical
  rw [←card_neighborFinset_eq_degree]
  exact card_filter_add_card_filter_not _

theorem cutFlipAway (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool) (v : V) :
    cutAway H (Function.update p v (!p v)) v=cutAway H p v := by
  classical
  ext z
  simp only [cutAway,mem_filter,mem_univ,true_and]
  constructor <;> rintro ⟨ha,hp,h1,h2⟩ <;> refine ⟨ha,?_,h1,h2⟩
  · simpa [Function.update,h1,h2] using hp
  · simpa [Function.update,h1,h2] using hp

theorem cutFlipCard (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool) (v : V) :
    (cutNeighbors H (Function.update p v (!p v)) v).card=
      H.degree v-(cutNeighbors H p v).card := by
  classical
  have he:cutNeighbors H (Function.update p v (!p v)) v=H.neighborFinset v\cutNeighbors H p v := by
    ext w
    simp only [cutNeighbors,mem_filter,mem_sdiff,mem_neighborFinset]
    by_cases ha:H.Adj v w
    · have hw:w≠v:=(H.ne_of_adj ha).symm
      simp only [Function.update,ha,true_and]
      cases p v <;> cases p w <;> simp [hw]
    · simp [ha]
  have hs : cutNeighbors H p v⊆H.neighborFinset v:=filter_subset _ _
  rw [he,card_sdiff_of_subset hs,card_neighborFinset_eq_degree]

theorem localHalfOfMaximumCut (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool)
    (hmax : ∀ p', (cutPairs H p').card≤(cutPairs H p).card) (v : V) :
    H.degree v≤2*(cutNeighbors H p v).card := by
  classical
  have hh:=hmax (Function.update p v (!p v))
  rw [cutPairsDecompose _ _ v,cutPairsDecompose _ _ v,cutFlipAway,cutFlipCard] at hh
  have hsub:=card_le_card (filter_subset (fun w=>p v≠p w) (H.neighborFinset v))
  rw [card_neighborFinset_eq_degree] at hsub
  omega

-- MaxCutDegreeFour.lean
/-- Flipping one endpoint of a crossing edge removes exactly that edge
from the other endpoint's cut-neighbor set. -/
theorem crossingFlipOther (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool)
    (u v : V) (ha : H.Adj u v) (hc : p u≠p v) :
    cutNeighbors H (Function.update p u (!p u)) v=(cutNeighbors H p v).erase u := by
  classical
  have hvu:v≠u:=(H.ne_of_adj ha).symm
  ext w
  rw [mem_erase]
  simp only [cutNeighbors,mem_filter,mem_neighborFinset]
  by_cases hw:w=u
  · subst w
    constructor
    · rintro ⟨_,h⟩
      have hh:p v≠ !p u:=by simpa [Function.update,hvu] using h
      exfalso
      cases huP:p u <;> cases hvP:p v <;> simp [huP,hvP] at hh hc
    · rintro ⟨hn,_,_⟩
      exact False.elim (hn rfl)
  · simp [Function.update,hvu,hw]

/-- Two-vertex flip optimality strengthens local half cut on every
crossing edge: the sum of the two cut-degree excesses is at least two.
Written without integer subtraction. -/
theorem crossingMaxCutExcess (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool)
    (hmax : ∀ p', (cutPairs H p').card≤(cutPairs H p).card)
    (u v : V) (ha:H.Adj u v) (hc:p u≠p v):
    H.degree u+H.degree v+2≤
      2*((cutNeighbors H p u).card+(cutNeighbors H p v).card) := by
  classical
  let p1:=Function.update p u (!p u)
  let p2:=Function.update p1 v (!p1 v)
  have huSub:=card_le_card (filter_subset (fun w=>p u≠p w) (H.neighborFinset u))
  rw [card_neighborFinset_eq_degree] at huSub
  have hvSub:=card_le_card (filter_subset (fun w=>p v≠p w) (H.neighborFinset v))
  rw [card_neighborFinset_eq_degree] at hvSub
  have hmem:u∈cutNeighbors H p v:=mem_filter.mpr ⟨(H.mem_neighborFinset v u).mpr ha.symm,Ne.symm hc⟩
  have hpos:=card_pos.mpr (show (cutNeighbors H p v).Nonempty from ⟨u,hmem⟩)
  have hv1:(cutNeighbors H p1 v).card=(cutNeighbors H p v).card-1 := by
    change (cutNeighbors H (Function.update p u (!p u)) v).card=_
    rw [crossingFlipOther H p u v ha hc,card_erase_of_mem hmem]
  have he1 : (cutPairs H p1).card+2*(cutNeighbors H p u).card=
      (cutPairs H p).card+2*(H.degree u-(cutNeighbors H p u).card) := by
    rw [show p1=Function.update p u (!p u) from rfl,cutPairsDecompose _ _ u,cutPairsDecompose _ _ u,cutFlipAway,cutFlipCard]
    omega
  have he2 : (cutPairs H p2).card+2*(cutNeighbors H p1 v).card=
      (cutPairs H p1).card+2*(H.degree v-(cutNeighbors H p1 v).card) := by
    rw [show p2=Function.update p1 v (!p1 v) from rfl,cutPairsDecompose _ _ v,cutPairsDecompose _ _ v,cutFlipAway,cutFlipCard]
    omega
  rw [hv1] at he2
  have hh:=hmax p2
  omega

-- MaxCutCenterBalance.lean
/-- For nonneighbors other than the flipped vertex, the cut degree is unchanged. -/
theorem nonNeighborFlipOther (H : SimpleGraph V) [DecidableRel H.Adj] (p : V→Bool)
    (u v : V) (hne:v≠u) (ha:¬H.Adj u v) :
    cutNeighbors H (Function.update p u (!p u)) v=cutNeighbors H p v := by
  classical
  ext w
  simp only [cutNeighbors,mem_filter,mem_neighborFinset]
  by_cases hw:w=u
  · subst w
    have hnot : ¬H.Adj v u := fun h=>ha h.symm
    simp [hnot]
  · simp [Function.update,hne,hw]

#print axioms crossingMaxCutExcess
end
end ClackyTLIR
