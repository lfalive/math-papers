import TriangleJoin

namespace FixedTotals.TriangleJoin
open Finset
open scoped Classical
noncomputable section

variable {t : ℕ}

def redEdges : Mat (Point t)
  | .inl _, .inl _ => False
  | .inl _, .inr (_,k) => k = 0
  | .inr (_,k), .inl _ => k = 0
  | .inr (i,k), .inr (j,l) => i = j ∧ k = l ∧ k = 2

def redValue : Point t → ℕ
  | .inl _ => t
  | .inr (_,k) => if k = 0 then 3*t-1 else if k = 2 then 1 else 0

def blueValue : Point t → ℕ
  | .inl _ => 2*t+1
  | .inr (_,k) => if k = 0 then 3 else if k = 2 then 3*t+1 else 3*t+2

theorem both_values (ht : 2 ≤ t) : goodTotals (graph t) redValue blueValue := by
  rintro (u|⟨i,k⟩)
  · rw [low_row]
    simp only [redValue,blueValue]
    omega
  rw [high_row ht]
  fin_cases k <;> simp [redValue,blueValue] <;> omega

lemma red_count : row (redEdges (t:=t)) = redValue := by
  funext v
  rw [count]
  rcases v with u|⟨i,k⟩
  · have hw : ∀ j : Fin t, (∑ l : Fin 3, tick (redEdges (.inl u) (.inr (j,l)))) = 1 := by
      intro j
      rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
      simp [redEdges,tick]
    simp_rw [hw]
    simp [redEdges,tick,redValue]
  have he : ∀ j : Fin t, (∑ l : Fin 3, tick (redEdges (.inr (i,k)) (.inr (j,l)))) =
      if i=j then (if k=2 then 1 else 0) else 0 := by
    intro j
    by_cases hj : i=j
    · subst j
      fin_cases k <;> simp [redEdges,tick]
    simp [redEdges,tick,hj]
  simp_rw [he]
  fin_cases k <;> simp [Low,redValue,tick,redEdges]

lemma construction (ht : 2 ≤ t) : Red (graph t) redValue blueValue redEdges := by
  refine ⟨?_,red_count,?_,?_,?_⟩
  · rintro (u|⟨i,k⟩) (w|⟨j,l⟩) <;> simp [redEdges]
    grind
  · rintro (u|⟨i,k⟩) (w|⟨j,l⟩) <;> simp [redEdges,graph,link]
    grind
  · rintro (u|⟨i,k⟩) (w|⟨j,l⟩) <;> simp [redEdges,redValue,graph,link] <;> grind
  rintro (u|⟨i,k⟩) (w|⟨j,l⟩)
  · simp [graph,link]
  · fin_cases l <;> simp [blueValue,graph,link,redEdges] <;> omega
  · fin_cases k <;> simp [blueValue,graph,link,redEdges] <;> omega
  fin_cases k <;> fin_cases l <;> simp [blueValue,graph,link,redEdges] <;> omega

theorem colourable (ht : 2 ≤ t) : Painted (graph t) redValue blueValue :=
  fixedScore_iff.mpr ((red_iff (both_values ht)).mp ⟨_,construction ht⟩)

#print axioms colourable
end
end FixedTotals.TriangleJoin
