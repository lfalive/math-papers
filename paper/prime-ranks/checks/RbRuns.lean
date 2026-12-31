import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! Runs, including the case where the first run crosses the
left boundary of a block. Ranks start at zero. -/
open Finset
namespace RankSpacing

def starts (A : Finset ℕ) := A.filter fun x => x=0 ∨ x-1∉A

def splitBy (A X : Finset ℕ) :=
  ∀ x ∈ X, ∀ y ∈ X, x<y → ∃ z, x<z ∧ z<y ∧ z∉A

theorem starts_split {A : Finset ℕ} {a b : ℕ} :
    splitBy A (starts (A ∩ Ico a b)) := by
  intro x hx y hy h
  obtain ⟨hx,_⟩ := mem_filter.mp hx
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  obtain ⟨_,h1⟩ := mem_inter.mp hx
  obtain ⟨_,h2⟩ := mem_inter.mp hy
  rw [mem_Ico] at h1 h2
  have hn : y-1∉ A ∩ Ico a b := he.resolve_left (by omega)
  have hne : x ≠ y-1 := by rintro rfl;exact hn hx
  exact ⟨y-1,by omega,by omega,fun ha => hn (mem_inter.mpr ⟨ha,mem_Ico.mpr (by omega)⟩)⟩

theorem find_start {S : Finset ℕ} {x : ℕ} (hx : x∈S) :
    ∃ j ∈ starts S, j≤x ∧ ∀ y, j≤y → y≤x → y∈S := by
  induction x with
  | zero => exact ⟨0,mem_filter.mpr ⟨hx,Or.inl rfl⟩,le_rfl,fun y _ hy => by rwa [Nat.eq_zero_of_le_zero hy]⟩
  | succ x ih =>
    by_cases h : x∈S
    · obtain ⟨j,hj,hl,hx'⟩ := ih h
      refine ⟨j,hj,by omega,?_⟩
      intro y hy hy'
      rcases lt_or_eq_of_le hy' with h|h
      · exact hx' _ hy (by omega)
      · rwa [h]
    · exact ⟨x+1,mem_filter.mpr ⟨hx,Or.inr h⟩,le_rfl,fun y hl hu => by rwa [le_antisymm hu hl]⟩

theorem largest {S A X : Finset ℕ} (hs : S ⊆ A) (hx : X ⊆ S) (h : splitBy A X) :
    X.card ≤ (starts S).card := by
  classical
  let f := fun x => if hx : x∈S then (find_start hx).choose else 0
  have hf (x) (ht : x∈X) : f x ∈ starts S ∧ f x ≤ x ∧ ∀ y, f x ≤ y → y≤x → y∈S := by
    rw [show f x = _ from dite_eq_left (hx ht)]
    exact (find_start (hx ht)).choose_spec
  have ne (x) (hx : x∈X) (y) (hy : y∈X) (hlt : x<y) : f x ≠ f y := by
    intro he
    obtain ⟨z,hx',hy',hz⟩ := h x hx y hy hlt
    exact hz (hs ((hf y hy).2.2 z (he ▸ (hf x hx).2.1.trans hx'.le) hy'.le))
  apply card_le_card_of_injOn f (fun x hx => (hf x hx).1)
  intro x hx y hy e
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (ne x hx y hy h e)
  · exact h
  · exact False.elim (ne y hy x hx h e.symm)

theorem block_iff (A : Finset ℕ) (a b t : ℕ) :
    (∃ X ⊆ A ∩ Ico a b, t ≤ X.card ∧ splitBy A X) ↔ t ≤ (starts (A ∩ Ico a b)).card := by
  constructor
  · rintro ⟨X,hx,ht,he⟩
    exact ht.trans (largest inter_subset_left hx he)
  · exact fun h => ⟨_,filter_subset _ _,h,starts_split⟩

theorem cut_endpoints {A Z : Finset ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ A, y=x+1 → x∈Z ∨ y∈Z) :
    A.card ≤ (starts A).card+2*Z.card := by
  have he : A ⊆ starts A ∪ (Z ∪ Z.image (·+1)) := by
    intro y hy
    by_cases hs : y=0 ∨ y-1∉A
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy,hs⟩))
    push Not at hs
    have e : y=y-1+1 := by omega
    apply mem_union.mpr
    right
    rcases h (y-1) hs.2 y hy e with hh|hh
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨y-1,hh,e.symm⟩))
    · exact mem_union.mpr (Or.inl hh)
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans_eq
      (Nat.two_mul _).symm)) _))

end RankSpacing

#print axioms RankSpacing.starts_split
#print axioms RankSpacing.find_start
#print axioms RankSpacing.largest
#print axioms RankSpacing.block_iff
#print axioms RankSpacing.cut_endpoints
