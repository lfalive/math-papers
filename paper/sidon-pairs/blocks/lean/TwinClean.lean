import TwinTrip
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

variable {V S : Finset ℕ} {r f : ι → ℕ} {p q z w : ι × Bool}

lemma Guard.flat (h : Guard V S r f) (hpq : p ≠ q) (hpz : p ≠ z) (hpw : p ≠ w)
    (hzw : z ≠ w) (he : p.1=q.1) :
    point r f p + point r f q ≠ point r f z + point r f w := by
  rw [h.sum hpq he]
  by_cases hz : z.1=w.1
  · rw [h.sum hzw hz]
    intro hh
    have h1 := h.inj hh
    obtain ⟨i,s⟩ := p
    obtain ⟨j,t⟩ := z
    obtain ⟨k,b⟩ := w
    change i=j at h1
    change j=k at hz
    subst k
    subst j
    rw [sameRow hpz] at hzw
    have he' := sameRow hzw
    simp at he'
    exact hpw (by rw [he'])
  exact (h.gap hz _ (h.reserved _)).symm

lemma Guard.split (h : Guard V S r f) (hpz : p ≠ z) (hqw : q ≠ w)
    (he : p.1=z.1) (h1 : p.1 ≠ q.1) (h2 : z.1 ≠ w.1) :
    point r f p + point r f q ≠ point r f z + point r f w := by
  obtain ⟨i,s⟩ := p
  obtain ⟨j,t⟩ := z
  change i=j at he
  subst j
  rw [sameRow hpz]
  by_cases hz : q.1=w.1
  · obtain ⟨k,u⟩ := q
    obtain ⟨l,b⟩ := w
    change k=l at hz
    subst l
    rw [sameRow hqw]
    exact (h.two h1 s u).across
  have ht := h.three hz (Ne.symm h1) (Ne.symm h2) q.2 w.2 s
  rw [add_comm (point r f (i,s)),add_comm (point r f (i,!s))]
  exact ht.cross

lemma Guard.quad (h : Guard V S r f) (hpq : p ≠ q) (hpz : p ≠ z) (hpw : p ≠ w)
    (hqz : q ≠ z) (hqw : q ≠ w) (hzw : z ≠ w) :
    point r f p + point r f q ≠ point r f z + point r f w := by
  by_cases a : p.1=q.1
  · exact h.flat hpq hpz hpw hzw a
  by_cases b : z.1=w.1
  · exact (h.flat hzw hpz.symm hqz.symm hpq b).symm
  by_cases c : p.1=z.1
  · exact h.split hpz hqw c a b
  by_cases d : p.1=w.1
  · rw [add_comm (point r f z)]
    exact h.split hpw hqz d a (Ne.symm b)
  by_cases e : q.1=z.1
  · rw [add_comm (point r f p)]
    exact h.split hqz hpw e (Ne.symm a) b
  by_cases g : q.1=w.1
  · rw [add_comm (point r f p),add_comm (point r f z)]
    exact h.split hqw hpz g (Ne.symm a) (Ne.symm b)
  exact h.four a c d e g b p.2 q.2 z.2 w.2

theorem Guard.clean [Fintype ι] (h : Guard V S r f) : Clean V (point r f) univ :=
  ⟨fun i _ => (h.one i.1 i.2).pass,fun _ _ _ _ he => h.both he,
    fun _ _ _ _ _ _ h1 h2 h3 => h.trip h1 h2 h3,
    fun _ _ _ _ _ _ _ _ a b c d e g => h.quad a b c d e g⟩

#print axioms Guard.clean
end
end JointGrid.Whole
