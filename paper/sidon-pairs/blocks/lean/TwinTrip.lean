import TwinGuard
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def point (r f : ι → ℕ) (p : ι × Bool) := pt r f p.1 p.2

variable {V S : Finset ℕ} {r f : ι → ℕ} {i j k : ι} {p q z : ι × Bool}

lemma sameRow {s t : Bool} (h : (i,s) ≠ (i,t)) : t = !s :=
  both (fun e => h (by rw [e]))

lemma Guard.sum (h : Guard V S r f) (he : p ≠ q) (hpq : p.1 = q.1) :
    point r f p + point r f q = r p.1 := by
  obtain ⟨i,s⟩ := p
  obtain ⟨j,t⟩ := q
  change i=j at hpq
  subst j
  rw [sameRow he]
  exact pt_sum (h.low i) _

lemma Guard.gap (h : Guard V S r f) (hpq : p.1 ≠ q.1) :
    ∀ m ∈ S, point r f p + point r f q ≠ m := by
  exact (h.two hpq p.2 q.2).target

lemma Guard.both (h : Guard V S r f) (he : p ≠ q) :
    Unblocked V (point r f p) (point r f q) := by
  obtain ⟨i,s⟩ := p
  obtain ⟨j,t⟩ := q
  by_cases hij : i=j
  · subst j
    rw [sameRow he]
    exact h.joint i _
  exact (h.two hij s t).free

def TrioN (V : Finset ℕ) (x y z : ℕ) :=
  x+y ≠ z+z ∧ ∀ w ∈ V, x+y ≠ z+w

lemma Guard.repeat (h : Guard V S r f) (he : p ≠ z) (hpz : p.1=z.1) (hpq : p.1 ≠ q.1) :
    TrioN V (point r f p) (point r f q) (point r f z) := by
  obtain ⟨i,s⟩ := p
  obtain ⟨k,b⟩ := z
  change i=k at hpz
  subst k
  rw [sameRow he]
  have ht := h.two hpq s q.2
  exact ⟨ht.mid,ht.slant⟩

lemma Guard.trip (h : Guard V S r f) (he : p ≠ q) (hn : p ≠ z) (hk : q ≠ z) :
    TrioN V (point r f p) (point r f q) (point r f z) := by
  by_cases h1 : p.1=q.1
  · unfold TrioN
    rw [h.sum he h1]
    have hz := h.one z.1 z.2
    exact ⟨(hz.dbl _ (h.reserved _)).symm,fun w hw => (hz.add _ (h.reserved _) w hw).symm⟩
  by_cases h2 : p.1=z.1
  · exact h.repeat hn h2 h1
  by_cases h3 : q.1=z.1
  · unfold TrioN
    rw [add_comm (point r f p)]
    exact h.repeat hk h3 (Ne.symm h1)
  have ht := h.three h1 h2 h3 p.2 q.2 z.2
  exact ⟨ht.dbl,ht.old⟩

#print axioms Guard.trip
#print axioms Guard.both
end
end JointGrid.Whole
