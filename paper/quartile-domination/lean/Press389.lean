import ForceCost389

/-! The minimizer among all forced sets obeys the integer pressure inequalities. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def near (F : Finset V) (u : V) := (G.neighborFinset u).filter (live G F)
def room (F : Finset V) (u : V) := if live G F u then cap (G.degree u) else 2*P
def keep (R : Lin V) (F : Finset V) (v : V) :=
  score G R F v - if live G F v then tax (G.degree v) else 0
def potential (R : Lin V) (F : Finset V) := ∑ v, keep G R F v

def tight (F : Finset V) := ∀ u, u ∉ F → ∑ v ∈ near G F u, wt (G.degree v) ≤ room G F u
def unforced (d : ℕ) := value p d - if 3 ≤ d ∧ d ≤ 17 then tax d else 0

variable {F : Finset V} {R : Lin V} {u v : V}

theorem mem_near : v ∈ near G F u ↔ G.Adj u v ∧ live G F v := by simp [near]

theorem live_erase (u v : V) :
    live G (insert u F) v ↔ live G F v ∧ v ≠ u ∧ ¬G.Adj u v := by
  simp only [live,calm,mem_insert,disjoint_insert_right,mem_neighborFinset,G.adj_comm (v := v)]
  tauto

theorem keep_pressure (hr : coupled R ∅) (hu : u ∉ F) (v : V) :
    keep G R (insert u F) v - keep G R F v ≤
      (if v=u then scaleP*room G F u else 0) -
      (if v ∈ near G F u then scaleP*wt (G.degree v) else 0) := by
  by_cases he : v=u
  · subst v
    have h : u ∉ near G F u := by simp [near]
    have h' : ¬live G (insert u F) u := by simp [live_erase]
    rw [keep,keep,ite_eq_left rfl,ite_eq_right h,ite_eq_right h',sub_zero,sub_zero,room]
    by_cases hc : live G F u
    · rw [ite_eq_left hc,ite_eq_left hc]
      linarith only [self_exact G hr hc.1,raise_le hc.2]
    · rw [ite_eq_right hc,ite_eq_right hc,sub_zero,Nat.cast_mul,Nat.cast_ofNat]
      exact self_le G hr hu
  · rw [ite_eq_right he,keep,keep]
    by_cases hv : v ∈ near G F u
    · obtain ⟨ha,hb⟩ := (mem_near G).mp hv
      have h' : ¬live G (insert u F) v := by simp [live_erase,ha]
      rw [ite_eq_left hv,ite_eq_left hb,ite_eq_right h']
      linarith only [near_exact G hr hb.1 ha.symm,fall_ge hb.2]
    · have e : live G (insert u F) v ↔ live G F v := by
        rw [live_erase]
        exact ⟨And.left,fun h => ⟨h,he,fun hy => hv ((mem_near G).mpr ⟨hy,h⟩)⟩⟩
      rw [ite_eq_right hv]
      simp only [e]
      linarith only [other_le G (F := F) hr he]

theorem pressure (hr : coupled R ∅) (hm : ∀ X, potential G R F ≤ potential G R X) :
    tight G F := by
  intro u hu
  have h := sum_le_sum (s := univ) (fun v _ => keep_pressure G hr hu v)
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ u),← sum_filter,
    show univ.filter (fun v => v ∈ near G F u) = near G F u by ext; simp,← mul_sum] at h
  have h0 := hm (insert u F)
  unfold potential at h0
  have hl := sub_nonneg.mp ((sub_nonneg.mpr h0).trans h)
  rw [← Nat.cast_sum] at hl
  exact Nat.cast_le.mp (le_of_mul_le_mul_left hl scaleP_pos)

theorem start (hr : coupled R ∅) :
    potential G R ∅ = ∑ v, unforced (G.degree v) := by
  unfold potential
  apply sum_congr rfl
  intro v _
  rw [keep,direct G hr (by simp [calm])]
  simp [live,calm,unforced]

theorem best (hr : coupled R ∅) :
    ∃ F, tight G F ∧ potential G R F ≤ ∑ v, unforced (G.degree v) := by
  obtain ⟨F,_,hf⟩ := exists_min_image univ (potential G R) univ_nonempty
  exact ⟨F,pressure G hr (fun X => hf X (mem_univ _)),(hf ∅ (mem_univ _)).trans_eq (start G hr)⟩

#print axioms best
end
end WoW389.Lottery
