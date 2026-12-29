import RepairSupply

namespace RecurrentBasis.Repair

open Finset
open scoped Classical
noncomputable section

def previous (D : Set ℕ) (M : ℕ) (q : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  upto D (2*2^j) ∪ (range (M+1) ∪ (range j).image q)

structure Good (A D : Set ℕ) (M : ℕ) (q : ℕ → ℕ) (j z : ℕ) : Prop where
  mem : z ∈ A
  lo : 2^j ≤ z
  hi : 2*z ≤ 3*2^j
  gap : ∀ x ∈ previous D M q j, x+radius j < z ∨ z+radius j < x
  avoid : ∀ x ∈ previous D M q j, ∀ y ∈ previous D M q j, ∀ p ≤ j, z+p ≠ x+y

variable {A D : Set ℕ} {M n t j p : ℕ} {h q : ℕ → ℕ}

lemma prev_size (hj : M+10 ≤ j) : (previous D M q j).card ≤ weight D j := by
  have hle := card_image_le (s := range j) (f := q)
  have hu := card_union_le (range (M+1)) ((range j).image q)
  apply (card_union_le _ _).trans
  unfold weight
  rw [card_range] at hle
  rw [card_range] at hu
  omega

lemma chooseOne (hg : Growth A D M h) (hj : M+10 ≤ j) (q : ℕ → ℕ) :
    ∃ z, Good A D M q j z := by
  let V := previous D M q j
  let L := ((V ×ˢ V) ×ˢ range (j+1)).image fun w => w.1.1+w.1.2-w.2
  let W := V ×ˢ range (radius j+1)
  let X := W.image fun w => w.1+w.2
  let Y := W.image fun w => w.1-w.2
  have hv : V.card ≤ weight D j := prev_size hj
  have hl : L.card ≤ (weight D j)^2*(j+1) := by
    apply card_image_le.trans
    rw [card_product,card_product,card_range,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hv hv)
  have hw : W.card ≤ weight D j*(radius j+1) := by
    unfold W
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ hv
  have hx : X.card ≤ weight D j*(radius j+1) := card_image_le.trans hw
  have hy : Y.card ≤ weight D j*(radius j+1) := card_image_le.trans hw
  have hbad : (L ∪ (X ∪ Y)).card ≤ price D j := by
    apply (card_union_le _ _).trans
    have hh := card_union_le X Y
    unfold price
    rw [mul_assoc 2]
    omega
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt (hg.supply j hj))
  obtain ⟨_,ha,hh,hu⟩ := mem_filter.mp hz
  refine ⟨z,ha,hh,hu,?_,?_⟩
  · intro x he
    by_contra! hn
    apply hout
    apply mem_union.mpr
    right
    apply mem_union.mpr
    rcases le_total x z with h|h
    · exact .inl (mem_image.mpr ⟨(x,z-x),mem_product.mpr
        ⟨he,mem_range.mpr (by omega)⟩,show x+(z-x)=z by omega⟩)
    exact .inr (mem_image.mpr ⟨(x,x-z),mem_product.mpr
      ⟨he,mem_range.mpr (by omega)⟩,show x-(x-z)=z by omega⟩)
  intro x hx y hy p hp he
  apply hout
  exact mem_union.mpr (.inl (mem_image.mpr ⟨((x,y),p),mem_product.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩,mem_range.mpr (by omega)⟩,show x+y-p=z by omega⟩))

def keys (hg : Growth A D M h) (j : ℕ) : ℕ :=
  if hj : M+10 ≤ j then
    Classical.choose (chooseOne hg hj fun i => if _ : i < j then keys hg i else 0)
  else 0
termination_by j

structure Schedule (A D : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) : Prop extends Growth A D M h where
  sub : D ⊆ A
  key : ∀ j ≥ M+10, Good A D M q j (q j)

theorem setup (hd : D ⊆ A) (hs : Supply A D) (hr : Room A D) (P : ℕ) :
    ∃ M h q, P ≤ M ∧ Schedule A D M h q := by
  obtain ⟨M,h,hp,hg⟩ := slow hs hr P
  refine ⟨M,h,keys hg,hp,hg,hd,fun j hj => ?_⟩
  let q' (i : ℕ) := if i < j then keys hg i else 0
  have hv : previous D M (keys hg) j = previous D M q' j := by
    unfold previous
    have he : (range j).image (keys hg) = (range j).image q' := by
      apply image_congr
      intro i hi
      simp [q',mem_range.mp hi]
    rw [he]
  have e : keys hg j = Classical.choose (chooseOne hg hj q') := by
    conv => lhs; rw [keys,dite_eq_left hj]
  rw [e]
  have hgood := Classical.choose_spec (chooseOne hg hj q')
  exact ⟨hgood.mem,hgood.lo,hgood.hi,by rw [hv]; exact hgood.gap,
    by rw [hv]; exact hgood.avoid⟩

end
end RecurrentBasis.Repair
