import Colors
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000
open SimpleGraph
variable {G : SimpleGraph V} {r b : V → ℕ}

def flex (G : SimpleGraph V) (r b : V → ℕ) (i j : V) :=
  G.Adj i j ∧ r i ≠ r j ∧ b i ≠ b j

def CrossBound (G : SimpleGraph V) (r b : V → ℕ) :=
  ∀ S T : Finset V, Disjoint S T →
    area (flex G r b) S T ≤ (∑ i ∈ S, freeQuota G b r i) + ∑ j ∈ T, freeQuota G r b j

def Criterion (G : SimpleGraph V) (r b : V → ℕ) :=
  goodTotals G r b ∧ sep G r b ∧ (∀ i, row (tie G b) i ≤ r i) ∧
    (∀ i, row (tie G r) i ≤ b i) ∧ CrossBound G r b

lemma row_split (hs : sep G r b) (i : V) :
    row (loose G r b) i + row (tie G b) i + row (tie G r) i = row G.Adj i + 1 := by
  let H : Mat V := fun x y => G.Adj x y ∨ x=y
  let K : Mat V := fun x y => loose G r b x y ∨ tie G b x y
  have hh : row H i = row G.Adj i + 1 := by
    have hi : row (Eq : Mat V) i = 1 := by simp [row_eq,tick]
    rw [row_sum (R := H) (F := G.Adj) (D := Eq) (fun _ _ => Iff.rfl)
      (fun _ _ e => e.ne),hi]
  have he : ∀ x y, H x y ↔ K x y ∨ tie G r x y := by
    intro x y
    simp only [H,K,loose,tie]
    tauto
  have hd : ∀ x y, K x y → ¬tie G r x y := by
    rintro x y ((h | ⟨_,h,_⟩) | ⟨e,t⟩) ⟨f,z⟩
    · exact f.ne h
    · exact h z
    · exact hs e z t
  have hk : ∀ x y, loose G r b x y → ¬tie G b x y := by
    rintro x y (h | ⟨_,_,h⟩) ⟨e,t⟩
    · exact e.ne h
    · exact h t
  rw [←hh,row_sum he hd,row_sum (R := K) (fun _ _ => Iff.rfl) hk]

lemma quota_add (ht : goodTotals G r b) (hs : sep G r b) (hr : ∀ i, row (tie G b) i ≤ r i)
    (hb : ∀ i, row (tie G r) i ≤ b i) (i : V) :
    freeQuota G r b i + freeQuota G b r i = row (loose G r b) i := by
  have := ht i
  have := row_split hs i
  have := hr i
  have := hb i
  unfold freeQuota
  omega

lemma blue_ok (h : Admissible G r b) (i : V) : row (tie G r) i ≤ b i := by
  have hu := (disj_iff loose_symm).mpr h.2.2.2 {i} ∅
  simp only [sum_singleton,sum_empty,zero_add,compl_empty,area] at hu
  rw [←row_eq] at hu
  have := h.1 i
  have := row_split h.2.1 i
  unfold freeQuota at hu
  omega

lemma cross_eq (ht : goodTotals G r b) (hs : sep G r b) (hr : ∀ i, row (tie G b) i ≤ r i)
    (hb : ∀ i, row (tie G r) i ≤ b i) {S T : Finset V} (hd : Disjoint S T) :
    area (flex G r b) S T + area (loose G r b) S Tᶜ =
      ∑ i ∈ S, freeQuota G r b i + ∑ i ∈ S, freeQuota G b r i := by
  have he : area (flex G r b) S T = area (loose G r b) S T := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hn : i ≠ j := fun e => Finset.disjoint_left.mp hd hi (e.symm ▸ hj)
    simp [loose,flex,hn]
  rw [he,←area_right S disjoint_compl_right,sup_compl_eq_top,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [quota_add ht hs hr hb,row_eq]
  rfl

theorem admissible_iff : Admissible G r b ↔ Criterion G r b := by
  constructor
  · intro h
    have hb := blue_ok h
    obtain ⟨ht,hs,hr,hc⟩ := h
    refine ⟨ht,hs,hr,hb,?_⟩
    intro S T hd
    have := cross_eq ht hs hr hb hd
    have := hc S T hd
    omega
  · rintro ⟨ht,hs,hr,hb,hc⟩
    refine ⟨ht,hs,hr,?_⟩
    intro S T hd
    have := cross_eq ht hs hr hb hd
    have := hc S T hd
    omega

theorem scoreTest [DecidableRel G.Adj] : Painted G r b ↔ Criterion G r b :=
  fixedScore_iff.trans admissible_iff

#print axioms scoreTest
end
end FixedTotals
