import FourLayerCircleObstruction
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

def horizontalWidth (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty) (i:ℕ):ℝ :=
  (P i).sup' (hp i) Prod.fst - (P i).inf' (hp i) Prod.fst

theorem support_antipodes_width (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty)
    (h:ℕ→ℝ) (i:ℕ) :
    interfaceSupport P hp h i 0 + interfaceSupport P hp h i Real.pi =
      (horizontalWidth P hp i + horizontalWidth P hp (i+1))/(h (i+1)-h i) := by
  have S (k:ℕ) : (P k).sup' (hp k) (fun y:ℝ×ℝ=> -y.1) = - (P k).inf' (hp k) Prod.fst := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro y hy
      have H:=Finset.inf'_le Prod.fst hy
      linarith
    · obtain ⟨y,hy,he⟩:=Finset.exists_mem_eq_inf' (hp k) Prod.fst
      have H:=Finset.le_sup' (fun z:ℝ×ℝ=> -z.1) hy
      rw [he]
      exact H
  have I (k:ℕ) : (P k).inf' (hp k) (fun y:ℝ×ℝ=> -y.1) = - (P k).sup' (hp k) Prod.fst := by
    apply le_antisymm
    · obtain ⟨y,hy,he⟩:=Finset.exists_mem_eq_sup' (hp k) Prod.fst
      have H:=Finset.inf'_le (fun z:ℝ×ℝ=> -z.1) hy
      rw [he]
      exact H
    · apply Finset.le_inf'
      intro y hy
      have H:=Finset.le_sup' Prod.fst hy
      linarith
  unfold interfaceSupport layerSupportMax layerSupportMin horizontalWidth
  simp only [Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero,Real.cos_pi,Real.sin_pi,neg_one_mul,S,I]
  rw [←add_div]
  congr 1
  ring

/-- If some adjacent pair has strictly greatest normalized width in a
single horizontal direction, an odd projection exists. The four layers
may have unrelated shapes, positions, and cardinalities. -/
theorem four_layer_unique_width_odd
    (P:ℕ→Finset (ℝ×ℝ)) (hp:∀ i,(P i).Nonempty) (h:ℕ→ℝ)
    (hheight:∀ i<3,h i<h (i+1))
    (hw: ∃ i<3, ∀ j<3, j≠i →
       (horizontalWidth P hp j+horizontalWidth P hp (j+1))/(h (j+1)-h j) <
       (horizontalWidth P hp i+horizontalWidth P hp (i+1))/(h (i+1)-h i)) :
    ∃ u:P3,u≠0 ∧ Odd (((range 4).biUnion (fun i=>(P i).image (fun y:ℝ×ℝ=>(!₂[y.1,y.2,h i]:P3)))).image (fun p=>inner ℝ p u)).card := by
  classical
  by_contra H
  have O:=four_layer_circle_obstruction P hp h hheight H
  obtain ⟨i,hi,hmax⟩:=hw
  have W (k:ℕ):interfaceSupport P hp h k 0+interfaceSupport P hp h k Real.pi =
      (horizontalWidth P hp k+horizontalWidth P hp (k+1))/(h (k+1)-h k) :=
    support_antipodes_width P hp h k
  rcases O with O|O|O
  · have h01: (horizontalWidth P hp 0+horizontalWidth P hp 1)/(h 1-h 0) =
       (horizontalWidth P hp 1+horizontalWidth P hp 2)/(h 2-h 1):=by
      rw [←W 0,←W 1,(O 0).1,(O Real.pi).1]
    have h20: (horizontalWidth P hp 2+horizontalWidth P hp 3)/(h 3-h 2) <
       (horizontalWidth P hp 0+horizontalWidth P hp 1)/(h 1-h 0):=by
      rw [←W 2,←W 0]; exact add_lt_add (O 0).2 (O Real.pi).2
    interval_cases i
    · exact (ne_of_lt (hmax 1 (by decide) (by decide))) h01.symm
    · exact (ne_of_lt (hmax 0 (by decide) (by decide))) h01
    · exact (not_lt_of_ge h20.le) (hmax 0 (by decide) (by decide))
  · have h02: (horizontalWidth P hp 0+horizontalWidth P hp 1)/(h 1-h 0) =
       (horizontalWidth P hp 2+horizontalWidth P hp 3)/(h 3-h 2):=by
      rw [←W 0,←W 2,(O 0).1,(O Real.pi).1]
    have h10: (horizontalWidth P hp 1+horizontalWidth P hp 2)/(h 2-h 1) <
       (horizontalWidth P hp 0+horizontalWidth P hp 1)/(h 1-h 0):=by
      rw [←W 1,←W 0];exact add_lt_add (O 0).2 (O Real.pi).2
    interval_cases i
    · exact (ne_of_lt (hmax 2 (by decide) (by decide))) h02.symm
    · exact (not_lt_of_ge h10.le) (hmax 0 (by decide) (by decide))
    · exact (ne_of_lt (hmax 0 (by decide) (by decide))) h02
  · have h12: (horizontalWidth P hp 1+horizontalWidth P hp 2)/(h 2-h 1) =
       (horizontalWidth P hp 2+horizontalWidth P hp 3)/(h 3-h 2):=by
      rw [←W 1,←W 2,(O 0).1,(O Real.pi).1]
    have h01: (horizontalWidth P hp 0+horizontalWidth P hp 1)/(h 1-h 0) <
       (horizontalWidth P hp 1+horizontalWidth P hp 2)/(h 2-h 1):=by
      rw [←W 0,←W 1];exact add_lt_add (O 0).2 (O Real.pi).2
    interval_cases i
    · exact (not_lt_of_ge h01.le) (hmax 1 (by decide) (by decide))
    · exact (ne_of_lt (hmax 2 (by decide) (by decide))) h12.symm
    · exact (ne_of_lt (hmax 1 (by decide) (by decide))) h12

#print axioms support_antipodes_width
#print axioms four_layer_unique_width_odd
end
end OddProjectionResearch
