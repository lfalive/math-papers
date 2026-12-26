import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases
namespace OddProjectionResearch
open Set
/-- On a preconnected parameter space, if exactly two out of three continuous
real functions maximize at each point, the maximizing pair is globally fixed. -/
theorem fixed_double_max_pair {X:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f g h:X→ℝ) (hf:Continuous f) (hg:Continuous g) (hh:Continuous h)
    (hp:∀ x,(f x=g x ∧ h x<f x) ∨ (f x=h x ∧ g x<f x) ∨ (g x=h x ∧ f x<g x)) :
    (∀ x,f x=g x ∧ h x<f x) ∨ (∀ x,f x=h x ∧ g x<f x) ∨ (∀ x,g x=h x ∧ f x<g x) := by
  let A:Set X:={x|h x<f x ∧ h x<g x}
  let B:Set X:={x|g x<f x ∧ g x<h x}
  let C:Set X:={x|f x<g x ∧ f x<h x}
  have hA:IsOpen A:=(isOpen_lt hh hf).inter (isOpen_lt hh hg)
  have hB:IsOpen B:=(isOpen_lt hg hf).inter (isOpen_lt hg hh)
  have hC:IsOpen C:=(isOpen_lt hf hg).inter (isOpen_lt hf hh)
  have hAc:Aᶜ=B∪C:=by
    ext x
    change ¬(h x<f x ∧ h x<g x) ↔ (g x<f x ∧ g x<h x) ∨ (f x<g x ∧ f x<h x)
    have H:=hp x
    grind
  have hBc:Bᶜ=A∪C:=by
    ext x
    change ¬(g x<f x ∧ g x<h x) ↔ (h x<f x ∧ h x<g x) ∨ (f x<g x ∧ f x<h x)
    have H:=hp x
    grind
  have clA:IsClopen A:=⟨by rw[←isOpen_compl_iff,hAc];exact hB.union hC,hA⟩
  have clB:IsClopen B:=⟨by rw[←isOpen_compl_iff,hBc];exact hA.union hC,hB⟩
  rcases isClopen_iff.mp clA with ha|ha
  · rcases isClopen_iff.mp clB with hb|hb
    · right;right
      intro x
      have ha':x∉A:=by rw[ha];simp
      have hb':x∉B:=by rw[hb];simp
      rcases hp x with H|H|H
      · exact False.elim (ha' ⟨H.2,by rw[←H.1];exact H.2⟩)
      · exact False.elim (hb' ⟨H.2,by rw[←H.1];exact H.2⟩)
      · exact H
    · right;left
      intro x
      have hx:x∈B:=by rw[hb];simp
      change g x<f x ∧ g x<h x at hx
      rcases hp x with H|H|H
      · exact False.elim (by linarith [H.1,hx.1])
      · exact H
      · exact False.elim (by linarith [H.1,hx.2])
  · left
    intro x
    have hx:x∈A:=by rw[ha];simp
    change h x<f x ∧ h x<g x at hx
    rcases hp x with H|H|H
    · exact H
    · exact False.elim (by linarith [H.1,hx.1])
    · exact False.elim (by linarith [H.1,hx.2])

#print axioms fixed_double_max_pair
end OddProjectionResearch
