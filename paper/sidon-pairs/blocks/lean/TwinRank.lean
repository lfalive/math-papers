import TwinExtend
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

variable {S U T : Finset ℕ} {L : ℕ → Finset ℕ}

def smallRanks (L : ℕ → Finset ℕ) (S U : Finset ℕ) :=
  ∀ h c, U.card=c+h+1 →
    (U.filter fun i => fee h c (S.card-c) < (L i).card).card ≤ h

theorem Adverse.ranks (h : Adverse L S U) (hl : Sound L S) :
    smallRanks L S U := by
  intro q c he
  by_contra! hn
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq
    (show q+1 ≤ (U.filter fun i => fee q c (S.card-c) < (L i).card).card from hn)
  have hu := hb.trans (filter_subset _ _)
  obtain ⟨i,hi,hq⟩ := h.low hl hu (card_pos.mp (by omega))
  rw [card_sdiff_of_subset (sdiff_subset.trans h.1),card_sdiff_of_subset hu,hc,he,
    show c+q+1-(q+1)=c by omega,Nat.add_sub_cancel] at hq
  exact (mem_filter.mp (hb hi)).2.not_ge hq

theorem Filled.reduce {f : ℕ → ℕ} (hl : Sound L S) (h : Filled L S S f) (hs : U ⊆ S) :
    Filled L S U f := by
  have mono {X Y : Finset ℕ} (hxy : X ⊆ Y) : ends f X ⊆ ends f Y :=
    union_subset_union (image_mono _ hxy) (image_mono _ hxy)
  have size (X : Finset ℕ) : (ends f X).card ≤ 2*X.card := by
    unfold ends
    exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add card_image_le card_image_le)
  have card (X : Finset ℕ) (hx : X ⊆ S) : (ends f X).card = 2*X.card := by
    have he : ends f S = ends f X ∪ ends f (S \ X) := by
      conv_lhs => rw [←sdiff_union_of_subset hx]
      unfold ends
      rw [image_union,image_union]
      ac_rfl
    have h1 := h.size
    rw [he] at h1
    have h2 := card_union_le (ends f X) (ends f (S \ X))
    have h3 := size (S \ X)
    rw [card_sdiff_of_subset hx] at h3
    have := card_le_card hx
    have := size X
    omega
  refine ⟨fun i hi => h.fromList _ (hs hi),card U hs,?_,?_⟩
  · exact fun a ha b hb x hx y hy => h.sidon a (mono hs ha) b (mono hs hb) x (mono hs hx) y (mono hs hy)
  intro i hi a ha b hb he
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hf := hl i hi (f i) (h.fromList _ hi)
  have ha' := mono hs ha
  have hb' := mono hs hb
  have hm := h.sidon _ (show f i ∈ ends f S from mem_ends.mpr ⟨i,hi,.inl rfl⟩)
    _ (show i-f i ∈ ends f S from mem_ends.mpr ⟨i,hi,.inr rfl⟩) a ha' b hb' (by omega)
  have hh : f i ∈ ends f U := hm.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  have hx := card (insert i U) (insert_subset hi hs)
  have hh' : ends f (insert i U) = insert (i-f i) (ends f U) := by
    unfold ends at *
    rw [image_insert,image_insert,insert_union,union_insert,insert_comm,insert_eq_of_mem hh]
  rw [hh',card_insert_of_notMem hn] at hx
  have := card_insert_le (i-f i) (ends f U)
  have := card U hs
  omega

theorem ranked_iff (hl : Sound L S) :
    Feasible L S S ↔ ∀ U ⊆ S, U.Nonempty → smallRanks L S U → Feasible L S U := by
  constructor
  · exact fun ⟨f,h⟩ _ hs _ _ => ⟨f,h.reduce hl hs⟩
  intro h
  by_contra hn
  obtain ⟨U,hU⟩ := exists_bad hn
  exact hU.2.2.1 (h U hU.1 hU.2.1 (hU.ranks hl))

#print axioms ranked_iff
#print axioms Adverse.ranks
end
end JointGrid.Whole
