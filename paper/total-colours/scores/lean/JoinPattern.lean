import JoinConsecutive
import Mathlib.Data.Fintype.EquivFin

/-! A colouring attaining the smallest possible cap on the independent side. -/
namespace FixedTotals.TriangleJoin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {t : ℕ}

abbrev Cluster (t : ℕ) := Unit ⊕ Fin (t-1)
abbrev Label (t : ℕ) := Fin 2 ⊕ (Fin (t-1) × Fin 3)

def lower : Label t → ℕ
  | .inl _ => 1
  | .inr _ => 2

def start : Cluster t → ℕ
  | .inl _ => 0
  | .inr _ => 4

def outside : Label t → Cluster t → Fin 3 → Prop
  | .inl _, .inl _, k => k=2
  | .inl _, .inr _, _ => False
  | .inr _, .inl _, _ => False
  | .inr (a,w), .inr b, k => a=b ∧ (k=2 ∨ (k=0 ∧ w=0) ∨ (k=1 ∧ w≠0))

def inside : Cluster t → Fin 3 → Fin 3 → Prop
  | .inl _, k, l => k=1 ∧ l=1
  | .inr _, _, _ => True

lemma pattern (s : Label t) (j : Cluster t) (k : Fin 3) :
    (outside s j k → lower s ≠ start j+k.val) ∧
    (¬outside s j k → lower s+1 ≠ start j+k.val) := by
  rcases s with u|⟨u,w⟩ <;> rcases j with v|v <;> fin_cases k <;> simp [lower,start,outside]

lemma outgoing (s : Label t) :
    (∑ j : Cluster t, ∑ k : Fin 3, tick (outside s j k)) = lower s := by
  rw [Fintype.sum_sum_type]
  rcases s with u|⟨a,w⟩
  · have he (u' : Unit) :
        (∑ k : Fin 3, tick (outside (.inl u : Label t) (.inl u') k)) = 1 := by
      rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
      simp [outside,tick]
    simp_rw [he]
    simp [outside,tick,lower]
  have he (b : Fin (t-1)) :
      (∑ k : Fin 3, tick (outside (.inr (a,w)) (.inr b) k)) =
        if a=b then 2 else 0 := by
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    by_cases hb : a=b
    · subst b
      rw [sum_insert (by decide),sum_insert (by decide),sum_singleton]
      fin_cases w <;> simp [outside,tick]
    simp [outside,tick,hb]
  simp_rw [he]
  simp [outside,tick,lower]

lemma arrivals (j : Cluster t) (k : Fin 3) :
    (∑ s : Label t, tick (outside s j k)) +
    (∑ l : Fin 3, tick (inside j k l)) = start j+k.val := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rcases j with u|b
  · rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    fin_cases k <;> simp [outside,inside,tick,start]
  have he (a : Fin (t-1)) :
      (∑ w : Fin 3, tick (outside (.inr (a,w)) (.inr b) k)) =
        if a=b then k.val+1 else 0 := by
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    by_cases hb : a=b
    · subst b
      fin_cases k <;> simp [outside,tick]
    simp [outside,tick,hb]
  simp_rw [he]
  simp [outside,tick,start,inside]
  omega

#print axioms pattern
#print axioms arrivals
end
end FixedTotals.TriangleJoin
