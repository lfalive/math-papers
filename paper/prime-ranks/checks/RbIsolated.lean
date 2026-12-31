import RbDensity

open Finset
namespace RankSpacing

theorem keep_both {n : ℕ} (Z : Finset ℕ) :
    ∃ S ⊆ good n, (good n).card ≤ S.card+2*Z.card ∧
      reflected n S = S ∧ S.image (idx (oddPrimes n)) ⊆ ranks n \ Z := by
  let f := idx (oddPrimes n)
  let U := (good n).filter (fun p => f p∈Z)
  let R := U ∪ reflected n U
  let S := good n \ R
  have hsub : S ⊆ good n := sdiff_subset
  have hu : U.card ≤ Z.card := by
    apply card_le_card_of_injOn f (fun _ hx => (mem_filter.mp hx).2)
    exact (idx_inj _).mono (fun _ hp => (is_good (mem_filter.mp hp).1).1)
  have hr : R.card ≤ 2*Z.card := by
    rw [Nat.two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hu (card_image_le.trans hu))
  have half : ∀ p∈S, n-p ∈ S := by
    intro p hp
    obtain ⟨hg,hh⟩ := mem_sdiff.mp hp
    obtain ⟨_,hle,_,hm⟩ := is_good hg
    refine mem_sdiff.mpr ⟨hm,fun hr => hh ?_⟩
    rcases mem_union.mp hr with ha|ha
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨n-p,ha,Nat.sub_sub_self hle⟩))
    · obtain ⟨q,hq,e⟩ := mem_image.mp ha
      have := (is_good (mem_filter.mp hq).1).2.1
      change n-q=n-p at e
      exact mem_union.mpr (Or.inl (show p∈U from (show q=p by omega) ▸ hq))
  have hidx : S.image f ⊆ ranks n \ Z := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨p,hsub hp,rfl⟩,
      fun hz => (mem_sdiff.mp hp).2 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hsub hp,hz⟩)))⟩
  refine ⟨S,hsub,?_,?_,hidx⟩
  · have hd : good n ⊆ S ∪ R := by
      intro p hp
      by_cases e : p∈R
      · exact mem_union.mpr (Or.inr e)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp,e⟩))
    exact (card_le_card hd).trans ((card_union_le _ _).trans (Nat.add_le_add_left hr _))
  · ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact half _ hq
    · intro hp
      exact mem_image.mpr ⟨n-p,half _ hp,Nat.sub_sub_self (is_good (hsub hp)).2.1⟩


def isolated (A U : Finset ℕ) :=
  ∀ x∈U, ∀ y∈A, x≠y → x+1<y ∨ y+1<x

def surround (Z : Finset ℕ) := Z ∪ (Z.image (· + 1) ∪ Z.image (· - 1))

theorem surround_size (Z : Finset ℕ) : (surround Z).card ≤ 3*Z.card := by
  have h : (surround Z).card ≤ Z.card + (Z.card + Z.card) := by
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _
  omega

theorem isolate {Z A U : Finset ℕ} {d : ℕ} (hd : 1≤d) (he : separated d (A \ Z))
    (hu : U ⊆ A \ surround Z) : separated d U ∧ isolated A U := by
  have hs : U ⊆ A \ Z := fun _ hx => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (hu hx)).1,fun h => (mem_sdiff.mp (hu hx)).2 (mem_union.mpr (Or.inl h))⟩
  refine ⟨fun _ hx _ hy => he _ (hs hx) _ (hs hy),?_⟩
  intro x hx y hy hne
  by_cases hz : y∈Z
  · have hn := (mem_sdiff.mp (hu hx)).2
    by_contra! h
    apply hn
    apply mem_union.mpr
    right
    apply mem_union.mpr
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact Or.inr (mem_image.mpr ⟨y,hz,show y-1=x by omega⟩)
    · exact Or.inl (mem_image.mpr ⟨y,hz,show y+1=x by omega⟩)
  have ht := mem_sdiff.mpr ⟨hy,hz⟩
  rcases lt_or_gt_of_ne hne with hl|hl
  · have := he _ (hs hx) _ ht hl
    omega
  have := he _ ht _ (hs hx) hl
  omega

theorem symmetric_isolated {n d s : ℕ} (hd : 1≤d) (h : Distributed n d s) :
    ∃ S ⊆ good n, (good n).card < S.card+12*s ∧ reflected n S = S ∧
    separated d (S.image (idx (oddPrimes n))) ∧
    isolated (ranks n) (S.image (idx (oddPrimes n))) := by
  obtain ⟨Z,_,hz,he,_⟩ := h
  obtain ⟨S,hs,h1,h2,h3⟩ := keep_both (n:=n) (surround Z)
  have := surround_size Z
  exact ⟨S,hs,by omega,h2,isolate hd he h3⟩

theorem iso_split {U A : Finset ℕ} (hu : U ⊆ A) (hi : isolated A U) : splitBy A U := by
  intro x hx y hy h
  have := hi x hx y (hu hy) h.ne
  exact ⟨x+1,by omega,by omega,fun e => by
    have := hi x hx (x+1) e (by omega)
    omega⟩

end RankSpacing

#print axioms RankSpacing.keep_both
#print axioms RankSpacing.surround_size
#print axioms RankSpacing.isolate
#print axioms RankSpacing.symmetric_isolated
#print axioms RankSpacing.iso_split
