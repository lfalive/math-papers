import JoinPattern

namespace FixedTotals.TriangleJoin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {t : ℕ} (x : Low t ≃ Label t) (y : Fin t ≃ Cluster t)

def labelScore : Point t → ℕ
  | .inl u => lower (x u)
  | .inr (i,k) => start (y i) + k.val

def complementScore (v : Point t) := row (graph t).Adj v+1 - labelScore x y v

def chosen : Mat (Point t)
  | .inl _, .inl _ => False
  | .inl u, .inr (i,k) => outside (x u) (y i) k
  | .inr (i,k), .inl u => outside (x u) (y i) k
  | .inr (i,k), .inr (j,l) => i=j ∧ inside (y i) k l

theorem counts : row (chosen x y) = labelScore x y := by
  funext v
  rw [count]
  rcases v with u|⟨i,k⟩
  · have h := y.sum_comp (fun j => ∑ k : Fin 3, tick (outside (x u) j k))
    change (∑ i : Fin t, ∑ k : Fin 3, tick (outside (x u) (y i) k)) = _ at h
    have e : (∑ j : Low t, tick (chosen x y (.inl u) (.inl j))) = 0 := by
      simp [chosen,tick]
    rw [e,zero_add]
    exact h.trans (outgoing (x u))
  have he (j : Fin t) :
      (∑ l : Fin 3, tick (chosen x y (.inr (i,k)) (.inr (j,l)))) =
      if i=j then (∑ l : Fin 3, tick (inside (y i) k l)) else 0 := by
    by_cases hij : i=j
    · subst j
      simp [chosen]
    simp [chosen,hij,tick]
  simp_rw [he]
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  have h := x.sum_comp (fun s => tick (outside s (y i) k))
  change (∑ u : Low t, tick (outside (x u) (y i) k)) = _ at h
  simp only [chosen,labelScore]
  rw [h,arrivals]

lemma size_low (s : Label t) : lower s ≤ 2 := by cases s <;> simp [lower]

lemma size_high (i : Cluster t) : start i ≤ 4 := by cases i <;> simp [start]

lemma degrees (ht : 2 ≤ t) : goodTotals (graph t) (labelScore x y) (complementScore x y) := by
  intro v
  exact Nat.add_sub_of_le (by
    rcases v with u|⟨i,k⟩
    · rw [low_row,labelScore]
      have := size_low (x u)
      omega
    rw [high_row ht,labelScore]
    have := size_high (y i)
    omega)

lemma allowed : Paired (chosen x y) ∧
    ∀ ⦃i j⦄, chosen x y i j → i=j ∨ (graph t).Adj i j := by
  constructor
  · rintro (u|⟨i,k⟩) (w|⟨j,l⟩) <;> simp [chosen]
    rintro rfl h
    cases he : y i <;> simp [inside,he] at *
    tauto
  rintro (u|⟨i,k⟩) (w|⟨j,l⟩) <;> simp [chosen,graph,link]
  grind

lemma distinct (ht : 2 ≤ t) : Red (graph t) (labelScore x y)
    (complementScore x y) (chosen x y) := by
  have hg := degrees x y ht
  refine ⟨(allowed x y).1,counts x y,(allowed x y).2,?_,?_⟩
  · rintro (u|⟨i,k⟩) (w|⟨j,l⟩) h e
    · exact False.elim h
    · exact (pattern (x u) (y j) l).1 e
    · exact Ne.symm ((pattern (x w) (y i) k).1 e)
    change i=j ∧ k ≠ l at h
    rcases h with ⟨rfl,h⟩
    simp only [labelScore,ne_eq,Nat.add_left_cancel_iff]
    omega
  intro v w h neg he
  have hv := hg v
  have hw := hg w
  rcases v with u|⟨i,k⟩ <;> rcases w with z|⟨j,l⟩
  · exact h
  · have hh := (pattern (x u) (y j) l).2 neg
    rw [low_row,labelScore] at hv
    rw [high_row ht,labelScore] at hw
    omega
  · have hh := (pattern (x z) (y i) k).2 neg
    rw [high_row ht,labelScore] at hv
    rw [low_row,labelScore] at hw
    omega
  change i=j ∧ k ≠ l at h
  rcases h with ⟨rfl,h⟩
  rw [high_row ht,labelScore] at hv hw
  omega

#print axioms counts
#print axioms distinct
end
end FixedTotals.TriangleJoin
