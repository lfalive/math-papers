import TwinTable
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def Sound (L : ℕ → Finset ℕ) (S : Finset ℕ) := ∀ i ∈ S, ∀ t ∈ L i, t ≤ i

variable {B T S : Finset ℕ} {f : ℕ → ℕ} {L : ℕ → Finset ℕ}

theorem extend (hl : Sound L S) (ht : Filled L S T f) (hb : B ⊆ S) (hd : Disjoint T B)
    (hp : ∀ i : B, prices (ends f T) (S \ T) i <
      (kept L (ends f T) (S \ T) i.val).card) :
    Feasible L S (T ∪ B) := by
  have hr (i : B) : addr B i ∈ S \ T :=
    mem_sdiff.mpr ⟨hb i.property,disjoint_left.mp hd.symm i.property⟩
  obtain ⟨g,hg,hj⟩ := select (L:=L) ht.remain Subtype.val_injective
    hr (fun i => hl _ (hb i.property)) hp
  exact ⟨_,ht.join hd hg hj⟩

theorem extend_count (hl : Sound L S) (ht : Feasible L S T) (hb : B ⊆ S) (hd : Disjoint T B)
    (hp : ∀ i ∈ B, fee (B.card-1) T.card (S \ T).card < (L i).card) :
    Feasible L S (T ∪ B) := by
  obtain ⟨f,hf⟩ := ht
  apply extend hl hf hb hd
  intro i
  have hh := hp i.val i.property
  have hb' := kept_le L (ends f T) (S \ T) i.val
  have hp' := prices_le (ends f T) (S \ T) i
  rw [hf.size] at hb' hp'
  rw [Fintype.card_coe] at hp'
  unfold fee at hh
  omega

theorem extend_one (hl : Sound L S) (ht : Feasible L S T) {i : ℕ} (hi : i ∈ S) (hn : i ∉ T)
    (hp : fee 0 T.card (S \ T).card < (L i).card) : Feasible L S (insert i T) := by
  have h := extend_count hl ht (singleton_subset_iff.mpr hi) (disjoint_singleton_right.mpr hn)
    (by simpa using hp)
  simpa using h

def Adverse (L : ℕ → Finset ℕ) (S U : Finset ℕ) :=
  U ⊆ S ∧ U.Nonempty ∧ ¬Feasible L S U ∧ ∀ T, T ⊂ U → Feasible L S T

theorem exists_bad (h : ¬Feasible L S S) : ∃ U, Adverse L S U := by
  let P := S.powerset.filter fun T => ¬Feasible L S T
  have hh : P.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image P Finset.card hh
  obtain ⟨hu,hx⟩ := mem_filter.mp hU
  have hs := mem_powerset.mp hu
  refine ⟨U,hs,?_,hx,?_⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hx
    exact hx (empty _ _)
  intro T ht
  by_contra hn
  exact (Nat.not_le_of_lt (card_lt_card ht))
    (hmin T (mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans hs),hn⟩))

theorem Adverse.low {U : Finset ℕ} (h : Adverse L S U) (hl : Sound L S)
    (hb : B ⊆ U) (hn : B.Nonempty) :
    ∃ i ∈ B, (L i).card ≤ fee (B.card-1) (U \ B).card (S \ (U \ B)).card := by
  by_contra! hp
  have hs : U \ B ⊂ U := by
    refine ⟨sdiff_subset,?_⟩
    obtain ⟨i,hi⟩ := hn
    exact fun hx => (mem_sdiff.mp (hx (hb hi))).2 hi
  have hf := extend_count hl (h.2.2.2 _ hs) (hb.trans h.1) sdiff_disjoint hp
  rw [sdiff_union_of_subset hb] at hf
  exact h.2.2.1 hf

#print axioms Adverse.low
#print axioms extend
end
end JointGrid.Whole
