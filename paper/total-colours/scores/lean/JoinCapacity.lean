import JoinColours

/-! How many red incidences can enter the triangles from the independent side? -/
namespace FixedTotals.TriangleJoin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {t : ℕ} {r b : Point t → ℕ} {M : Mat (Point t)}

def fromLow (M : Mat (Point t)) (i : Fin t) (k : Fin 3) :=
  ∑ u : Low t, tick (M (.inr (i,k)) (.inl u))

def incoming (M : Mat (Point t)) (i : Fin t) := ∑ k : Fin 3, fromLow M i k

def capacity (r : Point t → ℕ) := ∑ u : Low t, r (.inl u)

lemma total_incoming (h : Red (graph t) r b M) :
    ∑ i : Fin t, incoming M i ≤ capacity r := by
  have each (u : Low t) :
      (∑ i : Fin t, ∑ k : Fin 3, tick (M (.inr (i,k)) (.inl u))) ≤ r (.inl u) := by
    rw [← h.2.1,count]
    have he (i : Fin t) (k : Fin 3) :
        M (.inr (i,k)) (.inl u) = M (.inl u) (.inr (i,k)) :=
      propext ⟨fun hh => h.1 hh,fun hh => h.1 hh⟩
    simp_rw [he]
    exact Nat.le_add_left _ _
  unfold incoming fromLow
  have he (i : Fin t) :
      (∑ k : Fin 3, ∑ u : Low t, tick (M (.inr (i,k)) (.inl u))) =
      ∑ u : Low t, ∑ k : Fin 3, tick (M (.inr (i,k)) (.inl u)) := sum_comm
  simp_rw [he]
  rw [sum_comm]
  exact sum_le_sum fun u _ => each u

lemma one_high (h : Red (graph t) r b M) (i : Fin t) (k : Fin 3) :
    r (.inr (i,k)) ≤ fromLow M i k + 3 := by
  have he (j : Fin t) (l : Fin 3) :
      tick (M (.inr (i,k)) (.inr (j,l))) ≤ tick (i=j) := by
    by_cases hh : M (.inr (i,k)) (.inr (j,l))
    · have h' : i=j := by
        rcases h.2.2.1 hh with e|e
        · exact (Prod.mk.inj (Sum.inr.inj e)).1
        exact e.1
      unfold tick
      rw [ite_eq_left h', ite_eq_left hh]
    simp [tick,hh]
  rw [← h.2.1,count]
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ j : Fin t, ∑ _ : Fin 3, tick (i=j) :=
      sum_le_sum fun j _ => sum_le_sum fun l _ => he j l
    _ = 3 := by simp [tick]

lemma supply (h : Red (graph t) r b M) (i : Fin t) (k : Fin 3) :
    r (.inr (i,k)) ≤ incoming M i + 3 :=
  (one_high h i k).trans (Nat.add_le_add_right (single_le_sum (f:=fromLow M i)
    (fun _ _ => Nat.zero_le _) (mem_univ k)) _)

def consecutive (r : Point t → ℕ) (i : Fin t) :=
  ∃ z : ℕ, ∀ j : Fin 3, ∃ k : Fin 3, r (.inr (i,k)) = z+j.val

lemma small_incoming (h : Red (graph t) r b M) {i : Fin t} (hi : consecutive r i)
    (hm : incoming M i ≤ 2) : ∃ k : Fin 3, r (.inr (i,k)) = 2 := by
  obtain ⟨z,hz⟩ := hi
  have hz' : z ≤ 2 := by
    obtain ⟨a,ha⟩ := hz 2
    obtain ⟨b,hb⟩ := hz 1
    change r (.inr (i,a)) = z+2 at ha
    change r (.inr (i,b)) = z+1 at hb
    have he : a≠b := by rintro rfl; omega
    have h' := sum_le_sum_of_subset (f:=fromLow M i) (subset_univ {a,b})
    rw [sum_pair he] at h'
    have ha' := (one_high h i a)
    have hb' := (one_high h i b)
    unfold incoming at hm
    omega
  obtain ⟨k,hk⟩ := hz ⟨2-z,by omega⟩
  exact ⟨k,hk.trans (Nat.add_sub_of_le hz')⟩

lemma zero_incoming (h : Red (graph t) r b M) {i : Fin t} (hi : consecutive r i)
    (hm : incoming M i = 0) : ∃ k : Fin 3, r (.inr (i,k)) = 1 := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨a,ha⟩ := hz 2
  change r (.inr (i,a)) = z+2 at ha
  have := supply h i a
  have hz' : z ≤ 1 := by omega
  obtain ⟨k,hk⟩ := hz ⟨1-z,by omega⟩
  exact ⟨k,hk.trans (Nat.add_sub_of_le hz')⟩

#print axioms total_incoming
#print axioms small_incoming
end
end FixedTotals.TriangleJoin
