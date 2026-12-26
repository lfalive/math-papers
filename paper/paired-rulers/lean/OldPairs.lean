import RulerResidual
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers
abbrev Slot := Unit ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ ⊕ ℕ)))
def slots (V : Finset ℕ) : Finset Slot :=
  ({()} : Finset Unit).disjSum ((triangle V).disjSum (V.offDiag.disjSum (V.disjSum V)))

def build (f : ℕ → ℕ) : Slot → Eqn
  | .inl _ => (1,-1,0)
  | .inr (.inl (i,j)) => (1,1,(f i:ℤ)+f j)
  | .inr (.inr (.inl (i,j))) => (1,-1,(f i:ℤ)-f j)
  | .inr (.inr (.inr (.inl i))) => (2,-1,(f i:ℤ))
  | .inr (.inr (.inr (.inr i))) => (-1,2,(f i:ℤ))

lemma slot_count (V : Finset ℕ) : 2*(slots V).card ≤ cost V.card := by
  have hh : V.card ≤ V.card*V.card := by
    by_cases hz : V.card = 0
    · simp [hz]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)
  have he := Nat.sub_add_cancel hh
  simp only [slots,card_disjSum,card_singleton,offDiag_card,cost]
  nlinarith [triangle_card V,twice_triangle V.card]

lemma slot_cover (V : Finset ℕ) (f : ℕ → ℕ) : cross (V.image f) ⊆ (slots V).image (build f) := by
  intro e he
  simp only [cross,mem_union,mem_singleton,mem_image] at he
  rcases he with (((rfl|⟨⟨i,j⟩,ht,rfl⟩)|⟨⟨i,j⟩,ht,rfl⟩)|⟨i,⟨j,hj,rfl⟩,rfl⟩)|⟨i,⟨j,hj,rfl⟩,rfl⟩
  · exact mem_image.mpr ⟨.inl (),by simp [slots],rfl⟩
  · have hh : i ∈ V.image f ∧ j ∈ V.image f := by
      rcases mem_union.mp ht with ht|ht
      · exact mem_product.mp (mem_filter.mp ht).1
      obtain ⟨z,hz,he⟩ := mem_image.mp ht
      simp only [Prod.mk.injEq] at he
      exact ⟨he.1 ▸ hz,he.2 ▸ hz⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh.1
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hh.2
    rcases lt_trichotomy k l with h|h|h
    · have hv : (k,l) ∈ triangle V :=
        mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hk,hl⟩,h⟩)
      exact mem_image.mpr ⟨.inr (.inl (k,l)),by simp [slots,hv],rfl⟩
    · subst l
      have hv : (k,k) ∈ triangle V := mem_union_right _ (mem_image.mpr ⟨k,hk,rfl⟩)
      exact mem_image.mpr ⟨.inr (.inl (k,k)),by simp [slots,hv],rfl⟩
    have hv : (l,k) ∈ triangle V :=
      mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hl,hk⟩,h⟩)
    exact mem_image.mpr ⟨.inr (.inl (l,k)),by simp [slots,hv],by simp [build,add_comm]⟩
  · obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have hv : (k,l) ∈ V.offDiag := mem_offDiag.mpr ⟨hk,hl,fun e => hn (congrArg f e)⟩
    exact mem_image.mpr ⟨.inr (.inr (.inl (k,l))),by simpa only [slots,inr_mem_disjSum,inl_mem_disjSum],rfl⟩
  · exact mem_image.mpr ⟨.inr (.inr (.inr (.inl j))),by simp [slots,hj],rfl⟩
  exact mem_image.mpr ⟨.inr (.inr (.inr (.inr j))),by simp [slots,hj],rfl⟩

#print axioms slot_cover
#print axioms slot_count
end JointGrid.Rulers
