import ExtremalDirection

/-! Interior and boundary arguments for the second contact.  The
    directions are hypotheses. These lemmas do not construct a polygon. -/

namespace FourContact
open Finset
open scoped Classical

namespace Direction.Peaks
variable {I D : Type} {A : Frame I D} {B : Direction A} {p q t : I}

lemma account (h : B.Peaks p q t) (p' : I) (hv : p' ∈ A.G.V)
    (hh : B.f p' = B.f p) (hl : B.L (A.R p q t) ≤ B.L (A.Z p)) :
    ∃ v ∈ A.G.V, B.f v = B.f p ∧ A.R v q t = A.Z p' := by
  have he : B.L (A.Z p') = B.L (A.Z p) := by rw [B.second,B.second,hh]
  have hc := h.clear (A.Z p') (hl.trans he.ge) he.ge
  obtain ⟨v,w,z,ha,hz⟩ := A.G.needsResidual A.R A.Z A.E A.symm A.even p' hv
    (fun v hv' => A.unique v hv' p' hv) hc
  have ⟨le,eq⟩ := h.activeUpper ha
  have l : B.L (A.R v w z) = B.L (A.R p q t) :=
    le_antisymm le (by rw [hz,he]; exact hl)
  have ⟨hf,hwz⟩ := eq l
  refine ⟨v,ha.1,hf,?_⟩
  rcases hwz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hz
  · exact (A.symm _ _ _).trans hz

/-- In a direction with unique minimum p and unique opposite q,
    the top two records must agree as vectors. -/
theorem interior (h : B.Peaks p q t)
    (hm : ∀ v ∈ A.G.V, B.f v = B.f p → v = p)
    (ho : A.G.O p = {q}) : A.R p q t = A.Z p := by
  rcases le_total (B.L (A.R p q t)) (B.L (A.Z p)) with hl | hl
  · obtain ⟨v,hv,he,hr⟩ := h.account p h.vp rfl hl
    rwa [hm v hv he] at hr
  have hc := h.clear (A.R p q t) le_rfl hl
  have ha : A.G.Active p q t := by
    have hn : t ≠ q := fun e => h.above.ne (congrArg _ e)
    exact ⟨h.vp,by simp [ho],mem_sdiff.mpr ⟨h.vt,by simp [ho,hn]⟩⟩
  have hu (v w z : I) (hv : A.G.Active v w z)
      (he : A.R v w z = A.R p q t) : v = p ∧ w = q ∧ z = t := by
    obtain ⟨hf,hpair⟩ := (h.activeUpper hv).2 (congrArg B.L he)
    have e := hm v hv.1 hf
    refine ⟨e,?_⟩
    rcases hpair with h1 | ⟨_,h2⟩
    · exact h1
    · have hn := (mem_sdiff.mp hv.2.2).2
      exact (hn (by simp [e,ho,h2])).elim
  obtain ⟨v,hv,he⟩ := A.G.needsTop A.R A.Z A.E A.symm A.even p q t ha hu hc
  have ⟨le,eq⟩ := h.topUpper hv
  have hc' := eq (le_antisymm le (by rw [he]; exact hl))
  rw [hm v hv hc'] at he
  exact he.symm

/-- At a neighbouring direction with two minima and the same two
    leaders, the other minimum must satisfy the same equation. -/
theorem boundary (h : B.Peaks p q t) (p' : I) (hv : p' ∈ A.G.V) (hn : p ≠ p')
    (hl : B.f p' = B.f p)
    (hm : ∀ v ∈ A.G.V, B.f v = B.f p → v = p ∨ v = p')
    (he : A.R p q t = A.Z p) : A.R p' q t = A.Z p' := by
  obtain ⟨v,hw,hf,hr⟩ := h.account p' hv hl (by rw [he])
  rcases hm v hw hf with h1 | h2
  · rw [h1,he] at hr
    exact (hn (A.unique p h.vp p' hv hr)).elim
  · rwa [h2] at hr

/-- A pair of exposing directions suffices to force c=1. -/
theorem lastGap (h : B.Peaks p q t)
    (hm : ∀ v ∈ A.G.V, B.f v = B.f p → v = p)
    (ho : A.G.O p = {q})
    {C : Direction A} (hc : C.Peaks p q t) (p' : I) (hv : p' ∈ A.G.V) (hn : p ≠ p')
    (hl : C.f p' = C.f p)
    (hm' : ∀ v ∈ A.G.V, C.f v = C.f p → v = p ∨ v = p') :
    A.c = 1 ∧ A.R p q t = A.Z p ∧ A.R p' q t = A.Z p' := by
  have e := h.interior hm ho
  have e' := hc.boundary p' hv hn hl hm' e
  refine ⟨?_,e,e'⟩
  have h₁ := congrArg B.L e
  have h₂ := congrArg B.L e'
  rw [B.first,B.second,eq_div_iff A.pos.ne'] at h₁ h₂
  have ht : B.f p < B.f p' :=
    lt_of_le_of_ne (h.low p' hv) fun hf => hn (hm p' hv hf.symm).symm
  have hr := mul_pos (lt_trans zero_lt_one A.one) (sub_pos.mpr ht)
  exact mul_left_cancel₀ hr.ne' (by linarith)

lemma sumZero (h : A.R p q t = A.Z p) (hc : A.c = 1) (C : Direction A) :
    C.f q + C.f t = 0 := by
  have hv := congrArg C.L h
  rw [C.first,C.second,hc,div_one] at hv
  linarith

end Direction.Peaks
end FourContact

#print axioms FourContact.Direction.Peaks.account
#print axioms FourContact.Direction.Peaks.interior
#print axioms FourContact.Direction.Peaks.boundary
#print axioms FourContact.Direction.Peaks.lastGap
#print axioms FourContact.Direction.Peaks.sumZero
