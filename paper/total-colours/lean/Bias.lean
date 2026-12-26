import FourMatchingColors
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

def NoFourTriangle (H : SimpleGraph V) : Prop :=
  ∀ u v w, H.Adj u v → H.Adj u w → H.Adj v w →
    dg H u = 4 → dg H v = 4 → dg H w = 4 → False

variable {H : SimpleGraph V} [DecidableRel H.Adj]

def weight (H : SimpleGraph V) (v : V) : ℕ := if dg H v = 4 then 2 else 1

def mass (H : SimpleGraph V) (p : V → Bool) :=
  ∑ v, if p v then weight H v else 0

lemma weighted (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ p : V → Bool, (∀ q, (cutPairs H q).card ≤ (cutPairs H p).card) ∧
      ∀ q, (cutPairs H p).card ≤ (cutPairs H q).card → mass H p ≤ mass H q := by
  classical
  obtain ⟨p0,_,hm0⟩ := exists_max_image (univ : Finset (V→Bool))
    (fun p => (cutPairs H p).card) (by simp)
  let cand := (univ : Finset (V→Bool)).filter (fun p => (cutPairs H p).card=(cutPairs H p0).card)
  obtain ⟨p,hp,hopt⟩ := exists_min_image cand (mass H)
    ⟨p0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hmax (p' : V→Bool) : (cutPairs H p').card ≤ (cutPairs H p).card :=
    (hm0 p' (mem_univ _)).trans_eq (mem_filter.mp hp).2.symm
  refine ⟨p,hmax,?_⟩
  intro q hq
  exact hopt q (mem_filter.mpr ⟨mem_univ _,(le_antisymm (hmax q) hq).trans (mem_filter.mp hp).2⟩)

variable [DecidableEq V]
lemma mass_flip (H : SimpleGraph V) (p : V→Bool) (v : V) :
    mass H (Function.update p v (!p v)) + (if p v then weight H v else 0) =
    mass H p + (if !p v then weight H v else 0) := by
  classical
  unfold mass
  rw [←add_sum_erase _ _ (mem_univ v),←add_sum_erase univ (fun x => if p x then weight H x else 0)
    (mem_univ v)]
  have he : (∑ i ∈ univ.erase v, if Function.update p v (!p v) i then weight H i else 0) =
      ∑ i ∈ univ.erase v, if p i then weight H i else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [he,Function.update_self]
  omega

lemma flip_tie {p : V→Bool}
    (hmax : ∀ p', (cutPairs H p').card ≤ (cutPairs H p).card)
    {v : V} (hv : (sameNeighbors H p v).card = (cutNeighbors H p v).card) :
    ∀ p', (cutPairs H p').card ≤ (cutPairs H (Function.update p v (!p v))).card := by
  intro p'
  apply (hmax p').trans_eq
  have hh := sameCutDegree H p v
  rw [cutPairsDecompose _ _ v,cutPairsDecompose _ _ v,cutFlipAway,cutFlipCard]
  omega

variable {p : V → Bool}
lemma strict_side (hmax : ∀ q, (cutPairs H q).card ≤ (cutPairs H p).card)
    (hmin : ∀ q, (cutPairs H p).card ≤ (cutPairs H q).card → mass H p ≤ mass H q)
    (i : V) (hi : p i = true) : (sameNeighbors H p i).card < (cutNeighbors H p i).card := by
  have h1 := localHalfOfMaximumCut H p hmax i
  have h2 := sameCutDegree H p i
  by_contra! h
  have he : (sameNeighbors H p i).card = (cutNeighbors H p i).card := by omega
  have hh := hmin _ (flip_tie hmax he p)
  have ht := mass_flip H p i
  rw [ite_eq_left hi,ite_eq_right (show ¬(!p i)=true by simp [hi])] at ht
  have hw : 0 < weight H i := by unfold weight;split <;> decide
  omega

/-- Swapping the two endpoints preserves the maximum cut. The
minimum weight then forces the tied endpoint to have degree four. -/
lemma neighbor_four (hmax : ∀ q, (cutPairs H q).card ≤ (cutPairs H p).card)
    (hmin : ∀ q, (cutPairs H p).card ≤ (cutPairs H q).card → mass H p ≤ mass H q)
    (hd : ∀ i, dg H i ≤ 4)
    {u v : V} (ha : p u = true) (hu : 1 ≤ (sameNeighbors H p u).card)
    (h : H.Adj u v) (hne : p u ≠ p v)
    (hv : (sameNeighbors H p v).card = (cutNeighbors H p v).card) :
    dg H u = 4 ∧ dg H v = 4 := by
  have h0 := sameCutDegree H p u
  have h1 := sameCutDegree H p v
  have h2 := crossingMaxCutExcess H p hmax u v h hne
  have h3 : H.degree u ≤ 4 := by rw [←dg_eq]; exact hd u
  have h4 : dg H u = 4 := by rw [dg_eq];omega
  refine ⟨h4,?_⟩
  let q := Function.update p v (!p v)
  have hq : ∀ t, (cutPairs H t).card ≤ (cutPairs H q).card := flip_tie hmax hv
  have ht : (sameNeighbors H q u).card = (cutNeighbors H q u).card := by
    have he := sameCutDegree H q u
    have hm : v ∈ cutNeighbors H p u :=
      mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h,hne⟩
    unfold q at he ⊢
    rw [crossingFlipOther _ _ _ _ h.symm hne.symm,card_erase_of_mem hm] at he ⊢
    omega
  have hm := hmin _ (flip_tie hq ht p)
  have hv' : p v = false := by
    cases he : p v
    · rfl
    exact False.elim (hne (ha.trans he.symm))
  have hu' : q u = true := by simp [q,h.ne,ha]
  have hx := mass_flip H p v
  have hy := mass_flip H q u
  rw [show Function.update p v (!p v)=q from rfl] at hx
  simp only [hv',Bool.false_eq_true,ite_false,Bool.not_false,ite_true,add_zero] at hx
  simp only [hu',ite_true,Bool.not_true,Bool.false_eq_true,ite_false,add_zero] at hy
  rw [hu',Bool.not_true] at hm
  by_contra hn
  have he1 : weight H v = 1 := ite_eq_right hn
  have he2 : weight H u = 2 := ite_eq_left h4
  omega

lemma unique_tie {p : V→Bool}
    (hmax : ∀ p', (cutPairs H p').card ≤ (cutPairs H p).card)
    (hmin : ∀ q, (cutPairs H p).card ≤ (cutPairs H q).card → mass H p ≤ mass H q)
    (hh : ∀ i, dg H i ≤ 4) (ht : NoFourTriangle H)
    {u v w : V} (hpu : p u = true) (hu : 1 ≤ (sameNeighbors H p u).card)
    (ha : H.Adj u v) (hb : H.Adj u w) (hc : p u ≠ p v) (hd : p u ≠ p w)
    (hv : (sameNeighbors H p v).card = (cutNeighbors H p v).card)
    (hw : (sameNeighbors H p w).card = (cutNeighbors H p w).card) : v=w := by
  have h1 := sameCutDegree H p u
  have h2 := sameCutDegree H p v
  have h3 := sameCutDegree H p w
  have h4 := crossingMaxCutExcess H p hmax u v ha hc
  obtain ⟨h1',h2'⟩ := neighbor_four hmax hmin hh hpu hu ha hc hv
  have h3' := (neighbor_four hmax hmin hh hpu hu hb hd hw).2
  have hhu : H.degree u = 4 := by rw [←dg_eq];exact h1'
  by_contra hne
  have he : ¬H.Adj v w := fun h => ht u v w ha hb h h1' h2' h3'
  let q := Function.update p v (!p v)
  have hm : ∀ p', (cutPairs H p').card ≤ (cutPairs H q).card := flip_tie hmax hv
  have hq : q u ≠ q w := by simp [q,ha.ne,(Ne.symm hne),hd]
  have hx := crossingMaxCutExcess H q hm u w hb hq
  have hm' : v ∈ cutNeighbors H p u :=
    mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr ha,hc⟩
  unfold q at hx
  rw [crossingFlipOther _ _ _ _ ha.symm hc.symm,card_erase_of_mem hm',
    nonNeighborFlipOther _ _ _ _ (Ne.symm hne) he] at hx
  omega

#print axioms unique_tie
#print axioms neighbor_four
#print axioms strict_side
#print axioms weighted
end
end ClackyTLIR.Split
