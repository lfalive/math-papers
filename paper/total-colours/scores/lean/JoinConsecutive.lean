import JoinCapacity

/-! Consecutive triangle scores fail for every common translation within a triangle. -/
namespace FixedTotals.TriangleJoin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {t : ℕ} {r b : Point t → ℕ} {M : Mat (Point t)}

lemma exhaust (ht : 2 ≤ t) (h : Red (graph t) r b M) (hg : goodTotals (graph t) r b)
    (hl : ∀ u : Low t, r (.inl u) ≤ 1)
    {i : Fin t} {k : Fin 3} (hk : r (.inr (i,k)) = 2) :
    capacity r ≤ incoming M i := by
  have he (u : Low t) : r (.inl u) ≤ tick (M (.inr (i,k)) (.inl u)) := by
    by_cases hr : r (.inl u) = 0
    · simp [hr]
    have hu := hl u
    have hb := hg (.inl u)
    have hi := hg (.inr (i,k))
    rw [low_row] at hb
    rw [high_row ht] at hi
    have hm : M (.inr (i,k)) (.inl u) := by
      by_contra hn
      exact h.2.2.2.2 (i:=.inr (i,k)) (j:=.inl u) True.intro hn (by omega)
    simpa [tick,hm] using hu
  calc
    capacity r ≤ fromLow M i k := sum_le_sum fun u _ => he u
    _ ≤ incoming M i := single_le_sum (f:=fromLow M i) (fun _ _ => Nat.zero_le _) (mem_univ k)

theorem no_consecutive (ht : 2 ≤ t) (hl : ∀ u : Low t, r (.inl u) ≤ 1)
    (hh : ∀ i : Fin t, consecutive r i) : ¬ Painted (graph t) r b := by
  intro hp
  have ha := fixedScore_iff.mp hp
  obtain ⟨M,hm⟩ := (red_iff ha.1).mpr ha
  have hsum := total_incoming hm
  have he (i : Fin t) : incoming M i ≤ capacity r :=
    (single_le_sum (f:=incoming M) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hsum
  by_cases h0 : ∀ u : Low t, r (.inl u) = 0
  · let u : Low t := ⟨0,by omega⟩
    have hz : capacity r = 0 := sum_eq_zero fun j _ => h0 j
    have h := forced ht u hp fun i => by
      rw [h0 u]
      exact zero_incoming hm (hh i) (Nat.eq_zero_of_le_zero ((he i).trans_eq hz))
    have := h0 u
    omega
  push Not at h0
  obtain ⟨u,hu⟩ := h0
  have hu' : r (.inl u) = 1 := by have := hl u; omega
  have hb : capacity r < 3*t := by
    have h' : capacity r ≤ ∑ _ : Low t, (1:ℕ) := sum_le_sum fun i _ => hl i
    simp [Low] at h'
    omega
  obtain ⟨i,hi⟩ : ∃ i : Fin t, incoming M i ≤ 2 := by
    by_contra! hn
    have hw : (∑ _ : Fin t, (3:ℕ)) ≤ ∑ i, incoming M i := sum_le_sum fun i _ => hn i
    simp at hw
    omega
  obtain ⟨k,hk⟩ := small_incoming hm (hh i) hi
  have hf := (exhaust ht hm ha.1 hl hk).trans hi
  have h := forced ht u hp fun j => by
    rw [hu']
    exact small_incoming hm (hh j) ((he j).trans hf)
  omega

theorem obstruction (ht : 2 ≤ t) :
    (∃ r b, Painted (graph t) r b) ∧
    (∀ r b, (∀ u : Low t, r (.inl u) ≤ 1) →
      (∀ i : Fin t, consecutive r i) → ¬ Painted (graph t) r b) :=
  ⟨⟨_,_,colourable ht⟩,fun _ _ hl hh => no_consecutive ht hl hh⟩

#print axioms exhaust
#print axioms no_consecutive
#print axioms obstruction
end
end FixedTotals.TriangleJoin
