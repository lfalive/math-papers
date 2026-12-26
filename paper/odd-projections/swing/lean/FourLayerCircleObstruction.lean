import FourLayerFixedSupport
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

def layerSupportMax (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty) (i:ℕ) (θ:ℝ):ℝ:=
  (P i).sup' (hp i) (fun y=>Real.cos θ*y.1+Real.sin θ*y.2)
def layerSupportMin (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty) (i:ℕ) (θ:ℝ):ℝ:=
  (P i).inf' (hp i) (fun y=>Real.cos θ*y.1+Real.sin θ*y.2)
def interfaceSupport (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty) (h:ℕ→ℝ) (i:ℕ) (θ:ℝ):ℝ:=
  (layerSupportMax P hp i θ-layerSupportMin P hp (i+1) θ)/(h (i+1)-h i)

/-- Four horizontal layers with no odd projection must have two identical
normalized adjacent support functions, strictly above the third everywhere. -/
theorem four_layer_circle_obstruction
    (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty) (h:ℕ→ℝ)
    (hheight:∀ i<3,h i<h (i+1))
    (hno:¬∃ u:P3,u≠0 ∧ Odd (((range 4).biUnion (fun i=>(P i).image (fun y:ℝ×ℝ=>(!₂[y.1,y.2,h i]:P3)))).image (fun p=>inner ℝ p u)).card) :
    let R:=interfaceSupport P hp h
    (∀ θ,R 0 θ=R 1 θ ∧ R 2 θ<R 0 θ) ∨
    (∀ θ,R 0 θ=R 2 θ ∧ R 1 θ<R 0 θ) ∨
    (∀ θ,R 1 θ=R 2 θ ∧ R 0 θ<R 1 θ) := by
  have hdir (θ:ℝ):Real.cos θ≠0 ∨ Real.sin θ≠0:=by
    by_contra! H
    have H1:=Real.sin_sq_add_cos_sq θ
    rw[H.1,H.2] at H1
    norm_num at H1
  exact four_layer_fixed_support_obstruction P hp h Real.cos Real.sin Real.continuous_cos Real.continuous_sin hdir hheight hno

/-- If every pair of adjacent normalized support functions differs somewhere,
we obtain an actual nonzero odd projection. No relationship between the
four planar configurations or their sizes is needed. -/
theorem four_layer_distinct_support_odd
    (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty) (h:ℕ→ℝ)
    (hheight:∀ i<3,h i<h (i+1))
    (h01:∃ θ,interfaceSupport P hp h 0 θ≠interfaceSupport P hp h 1 θ)
    (h02:∃ θ,interfaceSupport P hp h 0 θ≠interfaceSupport P hp h 2 θ)
    (h12:∃ θ,interfaceSupport P hp h 1 θ≠interfaceSupport P hp h 2 θ) :
    ∃ u:P3,u≠0 ∧ Odd (((range 4).biUnion (fun i=>(P i).image (fun y:ℝ×ℝ=>(!₂[y.1,y.2,h i]:P3)))).image (fun p=>inner ℝ p u)).card := by
  classical
  by_contra H
  have O:=four_layer_circle_obstruction P hp h hheight H
  rcases O with O|O|O
  · obtain ⟨θ,hθ⟩:=h01
    exact hθ (O θ).1
  · obtain ⟨θ,hθ⟩:=h02
    exact hθ (O θ).1
  · obtain ⟨θ,hθ⟩:=h12
    exact hθ (O θ).1

#print axioms four_layer_circle_obstruction
#print axioms four_layer_distinct_support_odd
end
end OddProjectionResearch
