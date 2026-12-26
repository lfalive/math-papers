import FiniteOrderedLayerCount
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace PlanePair



def slope (p : ℝ × ℝ) := p.1 / p.2

theorem slopes (C : Finset (ℝ × ℝ)) (h : Odd C.card) :
    ∃ t ∈ C.image slope, Odd (C.filter (fun q => slope q = t)).card := by
  have e : C.card = ∑ t ∈ C.image slope, (C.filter (fun q => slope q = t)).card :=
    card_eq_sum_card_fiberwise (fun q hq => mem_image.mpr ⟨q,hq,rfl⟩)
  by_contra! hn
  rw [e] at h
  exact (Nat.not_odd_iff_even.mpr (even_sum _ hn)) h

def cut (A B : Finset ℝ) (t : ℝ) := (A.erase 0 ×ˢ B).filter (fun z => slope z = t)
def times (B : Finset ℝ) (t : ℝ) := B.image (fun y => t*y)

lemma count (A B : Finset ℝ) (t : ℝ) (ht : t ≠ 0) (hb : 0 ∉ B) :
    (cut A B t).card = (A ∩ times B t).card := by
  have aux {z : ℝ × ℝ} (hz : z ∈ cut A B t) : z.1 = t*z.2 := by
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    have hy : z.2 ≠ 0 := ne_of_mem_of_not_mem (mem_product.mp hp).2 hb
    exact (div_eq_iff hy).mp he
  refine card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_inter.mpr ⟨(mem_erase.mp hx).2,mem_image.mpr ⟨_,hy,(aux hz).symm⟩⟩
  · intro z hz w hw h
    exact Prod.ext h (mul_left_cancel₀ ht ((aux hz).symm.trans (h.trans (aux hw))))
  · intro x hx
    obtain ⟨ha,hb'⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
    have h0 : y ≠ 0 := ne_of_mem_of_not_mem hy hb
    exact ⟨(t*y,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr
      ⟨mul_ne_zero ht h0,ha⟩,hy⟩, (div_eq_iff h0).mpr rfl⟩,rfl⟩

theorem cross (A B : Finset ℝ) (ha : Odd (A.erase 0).card) (hb : Odd B.card)
    (hb0 : 0 ∉ B) : ∃ t : ℝ, t ≠ 0 ∧ Odd (A ∪ times B t).card := by
  let C := A.erase 0 ×ˢ B
  have hC : Odd C.card := by unfold C;rw [card_product];exact ha.mul hb
  have aux (t : ℝ) (ht : t ≠ 0) : (A ∪ times B t).card + (cut A B t).card = A.card + B.card := by
    have hh : (times B t).card = B.card := card_image_of_injective _ (fun _ _ e => mul_left_cancel₀ ht e)
    rw [count _ _ _ ht hb0,card_union_add_card_inter,hh]
  by_cases hp : Odd (A.card+B.card)
  · obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (insert (0:ℝ) (C.image slope))
    have h0 : t ≠ 0 := fun he => ht (mem_insert.mpr (Or.inl he))
    have he : cut A B t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact ht (mem_insert.mpr (Or.inr (mem_image.mpr ⟨z, (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)))
    have h := aux t h0
    rw [he,card_empty,add_zero] at h
    exact ⟨t,h0,h.symm ▸ hp⟩
  · obtain ⟨t,ht,ho⟩ := slopes C hC
    have h0 : t ≠ 0 := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      exact div_ne_zero (mem_erase.mp hx).1 (ne_of_mem_of_not_mem hy hb0)
    refine ⟨t,h0,?_⟩
    change Odd (cut A B t).card at ho
    rw [Nat.odd_iff] at ho hp ⊢
    have := aux t h0
    omega

#print axioms count
#print axioms cross
end PlanePair
end
end OddProjectionResearch
