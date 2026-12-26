import Bias
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable {H : SimpleGraph V} [DecidableRel H.Adj] {p : V → Bool}

def Best (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Bool) :=
  ∀ q, (cutPairs H q).card ≤ (cutPairs H p).card
def Cheap (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Bool) :=
  ∀ q, (cutPairs H p).card ≤ (cutPairs H q).card → mass H p ≤ mass H q
def Tied (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Bool) (v : V) :=
  H.degree v = 4 ∧ (cutNeighbors H p v).card = 2
def Fit (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Bool) (v : V) :=
  H.degree v = 4 ∧ (cutNeighbors H p v).card = 3
def Touch (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Bool) (u v : V) :=
  H.Adj u v ∧ p v = false ∧ Tied H p v

variable {u v w x y : V}

lemma Tied.eq (h : Tied H p v) :
    (sameNeighbors H p v).card = (cutNeighbors H p v).card := by
  have := sameCutDegree H p v;unfold Tied at h;omega

lemma touch_pair (hp : Best H p) (h : Fit H p u) (hu : p u=true)
    (hv : Touch H p u v) (hw : Touch H p u w) (hne : v ≠ w) : H.Adj v w := by
  by_contra ha
  let q := Function.update p v (!p v)
  have hm : Best H q := flip_tie hp hv.2.2.eq
  have hq : q u ≠ q w := by simp [q,hv.1.ne,hne.symm,hu,hw.2.1]
  have hx := crossingMaxCutExcess H q hm u w hw.1 hq
  have hc : p u ≠ p v := by simp [hu,hv.2.1]
  have hh : v ∈ cutNeighbors H p u := mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hv.1,hc⟩
  unfold q at hx
  rw [crossingFlipOther _ _ _ _ hv.1.symm hc.symm,card_erase_of_mem hh,
    nonNeighborFlipOther _ _ _ _ hne.symm ha] at hx
  have := hw.2.2
  unfold Tied at this
  unfold Fit at h
  omega

def turn (p : V → Bool) (u v : V) := Function.update (Function.update p v true) u false

lemma turn_best (hp : Best H p) (hc : Cheap H p) (h : Fit H p u)
    (hu : p u=true) (hv : Touch H p u v) :
    Best H (turn p u v) ∧ Cheap H (turn p u v) := by
  let q := Function.update p v true
  have hm : Best H q := by
    have hx := flip_tie hp hv.2.2.eq
    rw [hv.2.1,Bool.not_false] at hx
    exact hx
  have he : q u = true := by simp [q,hv.1.ne,hu]
  have hu' : Tied H q u := by
    have hn : p v ≠ p u := by simp [hu,hv.2.1]
    have hh : v ∈ cutNeighbors H p u :=
      mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hv.1,hn.symm⟩
    refine ⟨h.1,?_⟩
    have hx := congrArg Finset.card (crossingFlipOther H p v u hv.1.symm hn)
    rw [hv.2.1,Bool.not_false,card_erase_of_mem hh,h.2] at hx
    exact hx
  have hk := flip_tie hm hu'.eq
  rw [he,Bool.not_true] at hk
  refine ⟨hk,?_⟩
  intro r hr
  have hm' := hc _ ((hk p).trans hr)
  have hx := mass_flip H p v
  have hy := mass_flip H q u
  have h1 : weight H v = 2 := ite_eq_left (by rw [dg_eq];exact hv.2.2.1)
  have h2 : weight H u = 2 := ite_eq_left (by rw [dg_eq];exact h.1)
  simp only [hv.2.1,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,h1,add_zero] at hx
  simp only [he,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,h2,add_zero] at hy
  change mass H q = mass H p + 2 at hx
  change mass H (Function.update q u false) ≤ _
  omega

lemma turn_other (hu : p u=true) (hv : Touch H p u v)
    (hx : H.Adj u x) (hx0 : p x=false) (hn : x ≠ v) (ha : ¬ H.Adj v x) :
    (cutNeighbors H (turn p u v) x).card+1 = (cutNeighbors H p x).card := by
  let q := Function.update p v true
  have hu' : q u = true := by simp [q,hv.1.ne,hu]
  have hqx : q u ≠ q x := by simp [q,hv.1.ne,hu,hn,hx0]
  have hh : u ∈ cutNeighbors H q x := mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hx.symm,hqx.symm⟩
  have h := congrArg Finset.card (crossingFlipOther H q u x hx hqx)
  rw [hu',Bool.not_true,card_erase_of_mem hh] at h
  have ht := nonNeighborFlipOther H p v x hn ha
  rw [hv.2.1,Bool.not_false] at ht
  change cutNeighbors H q x = _ at ht
  have hp := card_pos.mpr (show (cutNeighbors H q x).Nonempty from ⟨_,hh⟩)
  change (cutNeighbors H (Function.update q u false) x).card+1 = _
  rw [h,←ht];omega

#print axioms touch_pair
#print axioms turn_best
#print axioms turn_other
end
end ClackyTLIR.Split
