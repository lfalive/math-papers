import MeetingTen

/-! From exposed vertices to the upper bound of five in Section 22.
    The finite geometric data are hypotheses. -/
namespace TenPoints
open Finset
open scoped Classical

variable {V : Type} [Zero V] [Neg V]

/-- For a vertex v of the Minkowski sum, choose a generic exposing
    direction. D denotes the *scaled* set of nonvertices. -/
structure Exposure (v : V) (D : Finset V) where
  f : V → ℝ
  A : Finset ℝ
  B : Finset ℝ
  M : ℝ
  E : ℝ
  a : ℝ
  gap : 0 < a
  evenA : Even A.card
  evenB : Even B.card
  left : M ∈ A
  le : ∀ x ∈ A, x ≤ M
  positive : 0 < E
  right : -E ∈ B
  ge : ∀ y ∈ B, -E ≤ y
  upper : M < a * E
  lower : -(a * E) < M
  image : f v = M + E
  origin : f 0 = 0
  negative : ∀ w, f (-w) = -f w
  asymmetric : ∀ t ∈ B, -t ∉ B → ∃ w ∈ D, f w = (1+a)*t
  separates : ∀ w ∈ insert 0 (D ∪ D.image Neg.neg), f v = f w → v = w
  even : ∀ t : ℝ, Even ((A.image (fun x => x - (1+a)*t)) ∪ B ∪ {-t,t}).card

lemma belongs {v : V} {D : Finset V} (h : Exposure v D) :
    v ∈ insert 0 (D ∪ D.image Neg.neg) := by
  let U := insert 0 (D ∪ D.image Neg.neg)
  have showMem (w : V) (hw : w ∈ U) (hf : h.f v = h.f w) : v ∈ U :=
    (h.separates w hw hf).symm ▸ hw
  let t := (h.M+h.E)/(1+h.a)
  have ht : (1+h.a)*t = h.M+h.E :=
    mul_div_cancel₀ _ (add_pos zero_lt_one h.gap).ne'
  by_cases hz : t = 0
  · apply showMem 0 (mem_insert_self _ _)
    rw [h.image,h.origin,← ht,hz,mul_zero]
  have bad : ¬(t ∈ h.B ↔ -t ∈ h.B) := by
    intro hs
    obtain ⟨k,hk⟩ := contact h.A h.B h.M h.E h.a h.gap h.evenA h.evenB
      h.left h.le h.positive h.right h.ge h.upper h.lower hz hs
    obtain ⟨j,hj⟩ := h.even t
    change ((h.A.image (fun x => x - (1+h.a)*t)) ∪ h.B ∪ {-t,t}).card = 2*k+1 at hk
    omega
  by_cases hp : t ∈ h.B
  · have hn : -t ∉ h.B := fun he => bad (iff_of_true hp he)
    obtain ⟨w,hw,he⟩ := h.asymmetric t hp hn
    exact showMem w (mem_insert_of_mem (mem_union_left _ hw)) (by rw [h.image,he,ht])
  have hn : -t ∈ h.B := by
    by_contra hh
    exact bad (iff_of_false hp hh)
  obtain ⟨w,hw,he⟩ := h.asymmetric (-t) hn (by simpa only [neg_neg] using hp)
  apply showMem (-w) (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hw)))
  rw [h.image,h.negative,he,mul_neg,neg_neg,ht]

theorem five (W D : Finset V) (hd : D.card ≤ 2)
    (h : ∀ v ∈ W, Nonempty (Exposure v D)) : W.card ≤ 5 := by
  have hs : W ⊆ insert 0 (D ∪ D.image Neg.neg) := fun v hv => belongs (h v hv).some
  have hc := card_le_card hs
  have hu := card_union_le D (D.image Neg.neg)
  have hi := card_insert_le 0 (D ∪ D.image Neg.neg)
  have hm : (D.image Neg.neg).card ≤ D.card := card_image_le
  omega

end TenPoints

#print axioms TenPoints.belongs
#print axioms TenPoints.five
