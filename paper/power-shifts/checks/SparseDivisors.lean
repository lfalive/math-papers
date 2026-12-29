import SparseSet
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Group.Hom.Defs

namespace SparseTransfer
open Finset

lemma factor {i j t : ℕ} (ht : 1 ≤ t) (h : i^2+t = j^2) :
    j-i ∈ t.divisors ∧ (t/(j-i)-(j-i))/2 = i := by
  have hl : i < j := lt_of_not_ge fun hh => by
    have := Nat.pow_le_pow_left hh 2
    omega
  have he : t = (j-i)*(i+j) := by
    rw [Nat.sub_mul]
    have h₂ : j*(i+j) = i*(i+j)+t := by nlinarith only [h]
    rw [h₂,Nat.add_sub_cancel_left]
  refine ⟨Nat.mem_divisors.mpr ⟨⟨i+j,he⟩,by omega⟩,?_⟩
  rw [he,Nat.mul_div_cancel_left _ (by omega)]
  omega

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable {J : ℕ} (φ : ℕ →+ G)

def squares (J : ℕ) := (Icc 1 J).image (fun i => φ (i^2))
def Faithful (J : ℕ) := ∀ x y, x ≤ 2*J^2 → y ≤ 2*J^2 → φ x = φ y → x = y

lemma by_divisors (hin : Faithful φ J) {t : ℕ} (ht : t ∈ Icc 1 (J^2)) :
    corr (ind (squares φ J)) (φ t) ≤ (t.divisors.card : ℝ) := by
  rw [count]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_image_le (f:=fun d => φ (((t/d-d)/2)^2)))
  intro x hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,he⟩ := mem_image.mp hy
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  have hu := Nat.pow_le_pow_left (mem_Icc.mp hi).2 2
  have hv := Nat.pow_le_pow_left (mem_Icc.mp hj).2 2
  have hh : i^2+t = j^2 := hin _ _ (by omega) (by omega) (by rw [map_add,he])
  obtain ⟨hd,hq⟩ := factor ht₁ hh
  exact mem_image.mpr ⟨j-i,hd,by rw [hq]⟩

omit [Fintype G] in
lemma square_gap {h : G} (hh : h ∈ gaps (squares φ J)) :
    h ∈ ({0} : Finset G) ∪ (Icc 1 (J^2)).image φ ∪ (Icc 1 (J^2)).image (fun t => -φ t) := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hh
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hu := Nat.pow_le_pow_left (mem_Icc.mp hi).2 2
  have hv := Nat.pow_le_pow_left (mem_Icc.mp hj).2 2
  change φ (i^2) - φ (j^2) ∈ _
  rcases lt_trichotomy (i^2) (j^2) with h|h|h
  · apply mem_union_right
    refine mem_image.mpr ⟨j^2-i^2,mem_Icc.mpr (by omega),?_⟩
    rw [neg_eq_iff_eq_neg,neg_sub,eq_sub_iff_add_eq,←map_add,Nat.sub_add_cancel h.le]
  · rw [h,sub_self]
    simp
  apply mem_union_left
  apply mem_union_right
  refine mem_image.mpr ⟨i^2-j^2,mem_Icc.mpr (by omega),?_⟩
  rw [eq_sub_iff_add_eq,←map_add,Nat.sub_add_cancel h.le]

#print axioms factor
#print axioms by_divisors
#print axioms square_gap
end SparseTransfer
