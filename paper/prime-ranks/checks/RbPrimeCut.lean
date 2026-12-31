import RbPrime

open Finset
namespace RankSpacing

def reflected (n : ℕ) (U : Finset ℕ) := U.image (fun p => n-p)

theorem clean_both {n d : ℕ} {Z : Finset ℕ} (h : separated d (ranks n \ Z)) :
    ∃ S ⊆ good n, (good n).card ≤ S.card+2*Z.card ∧
      reflected n S = S ∧ separated d (S.image (idx (oddPrimes n))) := by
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
  refine ⟨S,hsub,?_,?_,fun x hx y hy => h x (hidx hx) y (hidx hy)⟩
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

open scoped Classical
noncomputable def shifts (N D : Finset ℕ) :=
  N.filter fun n => ∀ p∈D, (n-p).Prime

theorem shift_transfer {X r W : ℕ} {N : Finset ℕ} (h : ∀ n∈N, n≤X)
    (hw : ∀ D ⊆ oddPrimes X, D.card = 2*r → (shifts N D).card ≤ W) :
    ∀ U ⊆ range (oddPrimes X).card, U.card = 2*r → (active N ranks U).card ≤ W := by
  intro U _ hu
  by_cases he : (active N ranks U).Nonempty
  · obtain ⟨n,hn⟩ := he
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    have hd := (pre_hit (h n ha) hb).1.trans hu
    apply le_trans _ (hw (pre X U) (filter_subset _ _) hd)
    apply card_le_card
    intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨ha,fun p hp =>
      (is_good ((pre_hit (h n ha) hb).2 hp)).2.2.1⟩
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

end RankSpacing

#print axioms RankSpacing.clean_both
#print axioms RankSpacing.shift_transfer
