import TwinJoin
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def fee (h c n : ℕ) := initial (2*c) n + more h (2*c) n
def kept (L : ℕ → Finset ℕ) (V R : Finset ℕ) (i : ℕ) := L i \ bad V R i
def naturals (T : Finset ℕ) := T.image (fun i : ℕ => (i:ℝ))

lemma kept_le (L : ℕ → Finset ℕ) (V R : Finset ℕ) (i : ℕ) :
    (L i).card ≤ (kept L V R i).card + initial V.card R.card := by
  have h : L i ⊆ kept L V R i ∪ bad V R i := by
    intro v hv
    by_cases ht : v ∈ bad V R i
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,ht⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl (bad_le V R i)))

theorem select [Fintype ι] {V R : Finset ℕ} {r : ι → ℕ} {L : ℕ → Finset ℕ}
    (hv : spare V R) (hi : Function.Injective r) (hr : ∀ i, r i ∈ R)
    (hl : ∀ i, ∀ t ∈ L (r i), t ≤ r i)
    (hh : ∀ i, prices (ι:=ι) V R i < (kept L V R (r i)).card) :
    ∃ f, (∀ i, f i ∈ L (r i)) ∧ Guard V R r f := by
  let A := fun i => naturals (kept L V R (r i))
  have h (i) : prices (ι:=ι) V R i < (A i).card := by
    unfold A naturals
    rw [card_image_of_injective _ (Nat.cast_injective (R:=ℝ))]
    exact hh i
  obtain ⟨x,hx,hb⟩ := (payBlock V R r).select A h
  choose f hf he using fun i => mem_image.mp (hx i)
  have hm (i) := (mem_sdiff.mp (hf i)).1
  have h0 := alone_of hr (fun i => hl i _ (hm i))
    (fun i => hv _ (hr i)) (fun i => (mem_sdiff.mp (hf i)).2)
  exact ⟨f,hm,to_guard hi h0 (fun i => (he i).symm) hb⟩

theorem select_full [Fintype ι] {V R : Finset ℕ} {r : ι → ℕ} {L : ℕ → Finset ℕ}
    {c : ℕ} (hc : V.card = 2*c)
    (hv : spare V R) (hi : Function.Injective r) (hr : ∀ i, r i ∈ R)
    (hl : ∀ i, ∀ t ∈ L (r i), t ≤ r i)
    (hh : ∀ i, fee (Fintype.card ι-1) c R.card < (L (r i)).card) :
    ∃ f, (∀ i, f i ∈ L (r i)) ∧ Guard V R r f := by
  apply select hv hi hr hl
  intro i
  have hb := kept_le L V R (r i)
  have hp := prices_le V R i
  have h0 := hh i
  rw [hc] at hb hp
  unfold fee at h0
  omega

#print axioms select
#print axioms select_full
end
end JointGrid.Whole
