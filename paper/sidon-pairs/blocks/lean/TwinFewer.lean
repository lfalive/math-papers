import TwinRebate
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def credit (h c : ℕ) := 6*c+4*h+1
def smaller (h c n : ℕ) := fee h c n - credit h c

theorem select_less [Fintype ι] {V R : Finset ℕ} {r : ι → ℕ} {L : ℕ → Finset ℕ}
    {c : ℕ} (hc : V.card = 2*c)
    (hv : spare V R) (hi : Function.Injective r) (hr : ∀ i, r i ∈ R)
    (hl : ∀ i, ∀ t ∈ L (r i), t ≤ r i)
    (hh : ∀ i, smaller (Fintype.card ι-1) c R.card < (L (r i)).card) :
    ∃ f, (∀ i, f i ∈ L (r i)) ∧ Guard V R r f := by
  let A := fun i => naturals (L (r i) \ reduced V R (r i))
  have h (i) : cheap (ι:=ι) V R i < (A i).card := by
    unfold A naturals
    rw [card_image_of_injective _ (Nat.cast_injective (R:=ℝ))]
    have h1 := fewer_one V R (hr i)
    have h2 : (L (r i)).card ≤ (L (r i) \ reduced V R (r i)).card + (reduced V R (r i)).card :=
      card_le_card_sdiff_add_card
    have h3 := cheaper V R hr hi i
    have h4 := prices_le V R i
    rw [hc] at h1 h4
    have h0 := hh i
    unfold smaller fee credit at h0
    omega
  obtain ⟨x,hx,hb⟩ := (pay_partial hr hi).select A h
  choose f hf he using fun i => mem_image.mp (hx i)
  have hm (i) := (mem_sdiff.mp (hf i)).1
  have h0 := reduced_safe hr (fun i => hl i _ (hm i))
    (fun i => hv _ (hr i)) (fun i => (mem_sdiff.mp (hf i)).2)
  have hw := restore (fun i => (he i).symm) h0.low hb
  exact ⟨f,hm,to_guard hi h0 (fun i => (he i).symm) hw⟩

variable {B T S U : Finset ℕ} {L : ℕ → Finset ℕ}

theorem better (hl : Sound L S) (ht : Feasible L S T) (hb : B ⊆ S) (hd : Disjoint T B)
    (hp : ∀ i ∈ B, smaller (B.card-1) T.card (S \ T).card < (L i).card) :
    Feasible L S (T ∪ B) := by
  obtain ⟨f,hf⟩ := ht
  have hr (i : B) : addr B i ∈ S \ T :=
    mem_sdiff.mpr ⟨hb i.property,disjoint_left.mp hd.symm i.property⟩
  obtain ⟨g,hg,hj⟩ := select_less (L:=L) hf.size hf.remain Subtype.val_injective
    hr (fun i => hl _ (hb i.property)) (by
      rw [Fintype.card_coe]
      exact fun i => hp i.val i.property)
  exact ⟨_,hf.join hd hg hj⟩

def fewerRanks (L : ℕ → Finset ℕ) (S U : Finset ℕ) :=
  ∀ h c, U.card=c+h+1 →
    (U.filter fun i => smaller h c (S.card-c) < (L i).card).card ≤ h

theorem Adverse.fewer (h : Adverse L S U) (hl : Sound L S) :
    fewerRanks L S U := by
  intro q c he
  by_contra! hn
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq
    (show q+1 ≤ (U.filter fun i => smaller q c (S.card-c) < (L i).card).card from hn)
  have hu := hb.trans (filter_subset _ _)
  have h0 : U \ B ⊂ U := by
    refine ⟨sdiff_subset,?_⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card by omega)
    exact fun hr => (mem_sdiff.mp (hr (hu hi))).2 hi
  apply h.2.2.1
  have h1 := better hl (h.2.2.2 _ h0) (hu.trans h.1) disjoint_sdiff_self_left (by
    intro i hi
    rw [card_sdiff_of_subset (sdiff_subset.trans h.1),card_sdiff_of_subset hu,hc,he,
      show c+q+1-(q+1)=c by omega,Nat.add_sub_cancel]
    exact (mem_filter.mp (hb hi)).2)
  rwa [sdiff_union_of_subset hu] at h1

#print axioms select_less
#print axioms better
#print axioms Adverse.fewer
end
end JointGrid.Whole
