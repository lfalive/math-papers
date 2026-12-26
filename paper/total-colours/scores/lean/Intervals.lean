import Weights
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000
open SimpleGraph
variable {G : SimpleGraph V} {r b : V → ℕ}

def IntervalWeights (G : SimpleGraph V) (r b : V → ℕ) (x : V → V → ℝ) :=
  (∀ i j, x i j = x j i) ∧ (∀ i j, 0 ≤ x i j) ∧
  (∀ i j, x i j ≤ (tick (flex G r b i j) : ℝ)) ∧
  ∀ i, (∑ j, x i j) ≤ (freeQuota G r b i : ℝ) ∧
    (freeQuota G r b i : ℝ) ≤ (∑ j, x i j) + 1

lemma table_of_interval {x : V → V → ℝ} (h : IntervalWeights G r b x) :
    ∃ w, RealTable (loose G r b) (freeQuota G r b) w := by
  let t := fun i => (freeQuota G r b i : ℝ) - ∑ j, x i j
  let w := fun i j => x i j + if i=j then t i else 0
  have hr (i : V) : ∑ j, w i j = (freeQuota G r b i : ℝ) := by
    simp [w,sum_add_distrib,t]
  have hc (i j : V) : w i j = w j i := by
    by_cases hij : i=j
    · subst j
      rfl
    · simp [w,hij,Ne.symm hij,h.1 i j]
  refine ⟨w,?_,?_,hr,?_⟩
  · intro i j
    apply add_nonneg (h.2.1 i j)
    split
    · exact sub_nonneg.mpr (h.2.2.2 i).1
    · exact le_rfl
  · intro i j
    have hx := h.2.2.1 i j
    by_cases hij : i=j
    · subst j
      simp [tick,flex] at hx
      simp [w,loose,tick,t]
      linarith [(h.2.2.2 i).2]
    · simpa [w,hij,loose,flex] using hx
  · intro j
    rw [←hr j]
    exact sum_congr rfl fun i _ => hc i j

lemma interval_of_fit {D : Mat V} (h : Fits (loose G r b) D (freeQuota G r b))
    (hs : Paired D) : ∃ x, IntervalWeights G r b x := by
  let x := fun i j => if i=j then (0:ℝ) else (tick (D i j) : ℝ)
  refine ⟨x,?_,?_,?_,?_⟩
  · intro i j
    have he : D i j = D j i := propext ⟨fun t => hs t,fun t => hs t⟩
    simp [x,he,eq_comm]
  · intro i j
    unfold x
    split
    · exact le_rfl
    · exact Nat.cast_nonneg _
  · intro i j
    by_cases e : i=j
    · subst j
      simp [x,tick,flex]
    · by_cases hd : D i j
      · have hf : flex G r b i j := (h.1 hd).resolve_left e
        simp [x,e,tick,hf,hd]
      · simp only [x,ite_eq_right e,tick,ite_eq_right hd,Nat.cast_zero]
        exact Nat.cast_nonneg _
  · intro i
    have he : (freeQuota G r b i : ℝ) = ∑ j, x i j + (tick (D i i) : ℝ) := by
      rw [←h.2.1,row_eq,Nat.cast_sum]
      have hn : (tick (D i i) : ℝ) = ∑ j, if i=j then (tick (D i i) : ℝ) else 0 := by simp
      conv_rhs => rhs; rw [hn]
      rw [←sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases e : i=j
      · subst j
        simp [x]
      · simp [x,e]
    rw [he]
    by_cases hd : D i i <;> simp [tick,hd]

theorem interval_iff [DecidableRel G.Adj] (ht : goodTotals G r b) (hs : sep G r b)
    (hr : ∀ i, row (tie G b) i ≤ r i) :
    Painted G r b ↔ ∃ x, IntervalWeights G r b x := by
  constructor
  · intro h
    have hc := (fixedScore_iff.mp h).2.2.2
    obtain ⟨D,hd,hp⟩ := (exact_factor loose_symm (fun _ => .inl rfl)).mpr hc
    exact interval_of_fit hd hp
  · exact fun ⟨_,h⟩ => (fractional_scores ht hs hr).mpr (table_of_interval h)

#print axioms interval_iff
end
end FixedTotals
