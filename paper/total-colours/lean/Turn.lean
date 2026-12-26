import Tight
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000
variable {H : SimpleGraph V} [DecidableRel H.Adj] {p : V → Bool}
variable {u v w x y a b : V}

lemma noncompeting (hp : Best H p) (hc : Cheap H p)
    (h : Fit H p u) (hu : p u=true) (hv : Touch H p u v)
    (hy : p y=true) (hy' : 1 ≤ (sameNeighbors H p y).card) (hd : H.degree y ≤ 4)
    (hne : y ≠ u) (hn : ¬ H.Adj u y) : ¬ H.Adj v y := by
  intro ha
  let q := Function.update p v true
  obtain ⟨hm,ht⟩ := turn_best hp hc h hu hv
  have hh := strict_side hm ht y (by simp [turn,hne,ha.ne.symm,hy])
  have he := sameCutDegree H (turn p u v) y
  have hx : cutNeighbors H (turn p u v) y = cutNeighbors H q y := by
    have ht' := nonNeighborFlipOther H q u y hne hn
    rw [show q u=true by simp [q,hv.1.ne,hu],Bool.not_true] at ht'
    exact ht'
  have hn' : p v ≠ p y := by simp [hv.2.1,hy]
  have h1 := crossingFlipOther H p v y ha hn'
  rw [hv.2.1,Bool.not_false] at h1
  have h2 : v ∈ cutNeighbors H p y :=
    mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr ha.symm,hn'.symm⟩
  rw [hx,show cutNeighbors H q y = _ from h1,card_erase_of_mem h2] at hh he
  have := sameCutDegree H p y
  omega

lemma away (h : ¬H.Adj v y) (hv : p v=false) (hy : p y=true) :
    cutNeighbors H (Function.update p v true) y = cutNeighbors H p y := by
  have hne : y ≠ v := by rintro rfl;simp [hv] at hy
  simpa [hv] using nonNeighborFlipOther H p v y hne h

lemma pin (hp : Best H p) (hc : Cheap H p) (h : Fit H p u) (hu : p u=true)
    (hv : Touch H p u v) (hw : H.Adj u w) (hw0 : p w=false) (hn : w ≠ v)
    (ha : ¬ H.Adj v w) (hpos : 1 ≤ (sameNeighbors H p w).card)
    (hd : H.degree w ≤ 4) : Fit H p w ∧ Tied H (turn p u v) w := by
  have he := turn_other hu hv hw hw0 hn ha
  have hm := localHalfOfMaximumCut H _ (turn_best hp hc h hu hv).1 w
  have hl := sameCutDegree H p w
  unfold Fit Tied
  omega

lemma obstruct (hp : Best H p) (hc : Cheap H p)
    (h : Fit H p u) (hu : p u=true) (hv : Touch H p u v)
    (hy : p y=true) (hy' : Fit H p y) (hne : y ≠ u) (hn : ¬ H.Adj u y)
    (hw : Tied H (turn p u v) w) (hw0 : p w=false) (hwv : w ≠ v) (hyw : H.Adj y w)
    (hx : Touch H p y x) (hxw : x ≠ w) (hvw : ¬ H.Adj w x) : H.Adj v x := by
  have h1 : 1 ≤ (sameNeighbors H p y).card := by
    have := sameCutDegree H p y;unfold Fit at hy';omega
  have hvy := noncompeting hp hc h hu hv hy h1 hy'.1.le hne hn
  have hxu := noncompeting hp hc hy' hy hx hu (by
    have := sameCutDegree H p u;unfold Fit at h;omega) h.1.le hne.symm (fun he => hn he.symm)
  have hxv : x ≠ v := by rintro rfl;exact hvy hx.1.symm
  have hux := show u ≠ x by intro e;exact (by decide : true ≠ false) (hu.symm.trans ((congrArg p e).trans hx.2.1))
  let q := Function.update p v true
  have hh (i : V) (hi : i ≠ u) (hi' : i ≠ v) (hvi : ¬ H.Adj v i) (hui : ¬ H.Adj u i) :
      cutNeighbors H (turn p u v) i = cutNeighbors H p i := by
    have hq := nonNeighborFlipOther H q u i hi hui
    rw [show q u=true by simp [q,hv.1.ne,hu],Bool.not_true] at hq
    have he := nonNeighborFlipOther H p v i hi' hvi
    rw [hv.2.1,Bool.not_false] at he
    exact hq.trans he
  have hyv : y ≠ v := by intro e;exact (by decide : true ≠ false) (hy.symm.trans ((congrArg p e).trans hv.2.1))
  have fy : Fit H (turn p u v) y := ⟨hy'.1,by rw [hh y hne hyv hvy hn,hy'.2]⟩
  have ty : turn p u v y=true := by simp [turn,hne,hyv,hy]
  have tw : Touch H (turn p u v) y w :=
    ⟨hyw,by simp [turn,hwv,show w ≠ u by rintro rfl;simp [hu] at hw0,hw0],hw⟩
  by_contra he
  have tx : Touch H (turn p u v) y x :=
    ⟨hx.1,by simp [turn,hux.symm,hxv,hx.2.1],hx.2.2.1,by
      rw [hh x hux.symm hxv he (fun e => hxu e.symm),hx.2.2.2]⟩
  exact hvw (touch_pair (turn_best hp hc h hu hv).1 fy ty tw tx hxw.symm)

#print axioms noncompeting
#print axioms pin
#print axioms obstruct
end
end ClackyTLIR.Split
