import StackObstruction

namespace OddProjectionResearch
open Finset
noncomputable section

def rowMap (A B : ℝ) (p : Plane) : ℝ := A*p.1+B*p.2

/-- The leftmost and rightmost columns have a common horizontal pair
unique at full width, provided their bottom and top are aligned. -/
theorem frame_gap (Q : Finset Plane) (l h t : ℝ) (hlt : l < h)
    (hl : (l,t) ∈ Q) (hh : (h,t) ∈ Q)
    (hbox : ∀ p ∈ Q, l ≤ p.1 ∧ p.1 ≤ h)
    (hleft : ∀ p ∈ Q, p.1 = l → t ≤ p.2)
    (hright : ∀ p ∈ Q, p.1 = h → p.2 ≤ t) :
    HGap Q (h-l) ∧ ∀ x, HGap Q x → x ≤ h-l := by
  classical
  constructor
  · have e : ((horizontalPairs Q).filter fun z => displacement z = h-l) =
        {((l,t),(h,t))} := by
      ext ⟨p,q⟩
      constructor
      · intro hm
        obtain ⟨hpair,hd⟩ := mem_filter.mp hm
        obtain ⟨hpq,he,_⟩ := mem_filter.mp hpair
        obtain ⟨hp,hq⟩ := mem_product.mp hpq
        change q.1 - p.1 = h-l at hd
        change p.2 = q.2 at he
        have hpl : p.1 = l := by linarith [(hbox p hp).1,(hbox q hq).2]
        have hqh : q.1 = h := by linarith [(hbox p hp).1,(hbox q hq).2]
        have hpt : p.2 = t := by linarith [hleft p hp hpl,hright q hq hqh]
        exact mem_singleton.mpr (Prod.ext (Prod.ext hpl hpt)
          (Prod.ext hqh (he.symm.trans hpt)))
      · intro hm
        have H : (p,q) = ((l,t),(h,t)) := mem_singleton.mp hm
        cases H
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hl,hh⟩,rfl,hlt⟩,rfl⟩
    unfold HGap
    rw [e,card_singleton]
    decide
  · intro x hx
    unfold HGap at hx
    have hp : 0 < ((horizontalPairs Q).filter fun z => displacement z = x).card := by
      rw [Nat.odd_iff] at hx
      omega
    obtain ⟨z,hz⟩ := card_pos.mp hp
    have hm := mem_filter.mp hz
    have hb := mem_product.mp (mem_filter.mp hm.1).1
    rw [← hm.2]
    exact sub_le_sub (hbox z.2 hb.2).2 (hbox z.1 hb.1).1

/-- For any nonconstant first coordinate, align the bottom point of the
leftmost column with the top of the rightmost. Ties are allowed at both
ends and no general-position choice is needed. The determinant is preserved. -/
theorem aligned_frame (P : Finset Plane) (A B C D l h : ℝ)
    (hlt : l < h) (hl : ∃ p ∈ P, rowMap A B p = l)
    (hh : ∃ q ∈ P, rowMap A B q = h)
    (hbox : ∀ p ∈ P, l ≤ rowMap A B p ∧ rowMap A B p ≤ h) :
    ∃ E F : ℝ, A*F-B*E = A*D-B*C ∧
      HGap (baseChange P A B E F) (h-l) ∧
      ∀ x, HGap (baseChange P A B E F) x → x ≤ h-l := by
  classical
  let L := P.filter fun p => rowMap A B p = l
  let R := P.filter fun p => rowMap A B p = h
  have hl' : L.Nonempty := by
    obtain ⟨p,hp,hpl⟩ := hl
    exact ⟨p,mem_filter.mpr ⟨hp,hpl⟩⟩
  have hh' : R.Nonempty := by
    obtain ⟨q,hq,hqh⟩ := hh
    exact ⟨q,mem_filter.mpr ⟨hq,hqh⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_min_image L (rowMap C D) hl'
  obtain ⟨q,hq,hn⟩ := exists_max_image R (rowMap C D) hh'
  have hp' := mem_filter.mp hp
  have hq' := mem_filter.mp hq
  let m := (rowMap C D q - rowMap C D p)/(h-l)
  let E := C-m*A
  let F := D-m*B
  let t := rowMap C D p - m*l
  have e (z : Plane) : E*z.1+F*z.2 = rowMap C D z - m*rowMap A B z := by
    unfold rowMap
    dsimp [E,F]
    ring
  have et : t = rowMap C D q - m*h := by
    have em : m*(h-l) = rowMap C D q - rowMap C D p :=
      div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    dsimp only [t]
    linarith
  refine ⟨E,F,by dsimp [E,F]; ring,?_⟩
  apply frame_gap _ l h t hlt
  · exact mem_image.mpr ⟨p,hp'.1,Prod.ext hp'.2 (by
      change E*p.1+F*p.2 = t
      rw [e,hp'.2])⟩
  · exact mem_image.mpr ⟨q,hq'.1,Prod.ext hq'.2 (by
      change E*q.1+F*q.2 = t
      rw [e,hq'.2,et])⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact hbox v hv
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    intro he
    change rowMap A B v = l at he
    change t ≤ E*v.1+F*v.2
    rw [e,he]
    exact sub_le_sub (hm v (mem_filter.mpr ⟨hv,he⟩)) (le_refl (m*l))
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    intro he
    change rowMap A B v = h at he
    change E*v.1+F*v.2 ≤ t
    rw [e,he,et]
    exact sub_le_sub (hn v (mem_filter.mpr ⟨hv,he⟩)) (le_refl (m*h))

#print axioms frame_gap
#print axioms aligned_frame
end
end OddProjectionResearch
