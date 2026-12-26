import Force389
import Exchange389
open SimpleGraph Finset
namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def zeroRows (S : Finset V) := univ.filter fun v => 3 ≤ G.degree v ∧ cnt G v S = 0 ∧ v ∉ S
def oneRows (S : Finset V) := univ.filter fun v => 3 ≤ G.degree v ∧ cnt G v S = 1 ∧ v ∉ S
def options (S : Finset V) (x : V) := insert x (G.neighborFinset x \ S)
def pool (S : Finset V) := zeroRows G S ∪ (oneRows G S).biUnion (options G S)

structure Trim (S T F : Finset V) : Prop where
  sub : T ⊆ S
  forced : F ⊆ oneRows G S
  safe : ∀ x, 3 ≤ G.degree x → x ∈ S ∨ 2 ≤ cnt G x S → x ∈ T ∨ 2 ≤ cnt G x T
  keep : ∀ x ∈ oneRows G S \ F, 1 ≤ cnt G x T

theorem option_size {S : Finset V} {x : V} (hx : x ∈ oneRows G S) :
    (options G S x).card = G.degree x := by
  have he := (mem_filter.mp hx).2.2.1
  have hsub : G.neighborFinset x ∩ S ⊆ G.neighborFinset x := inter_subset_left
  have hid : G.neighborFinset x \ S = G.neighborFinset x \ (G.neighborFinset x ∩ S) := by
    ext v
    simp only [mem_sdiff,mem_inter]; tauto
  unfold options
  rw [card_insert_of_notMem (by simp),hid,card_sdiff_of_subset hsub,
    G.card_neighborFinset_eq_degree,nbr_cnt,he]
  have := (mem_filter.mp hx).2.1
  omega

theorem forced_size {S F : Finset V} (hf : F ⊆ oneRows G S) :
    (zeroRows G S ∪ F).card = (zeroRows G S).card + F.card := by
  apply card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro x hx he
  have := (mem_filter.mp hx).2.2.1
  have := (mem_filter.mp (hf he)).2.2.1
  omega

variable {G} {S T F C : Finset V} (a : Trim G S T F)
include a

theorem Trim.covers (hc : Pack.hitsAll (oneRows G S \ F) (options G S) (C ∪ (zeroRows G S ∪ F))) :
    dominates G (T ∪ C ∪ (zeroRows G S ∪ F) ∪ low G) := by
  intro v hv
  simp only [mem_union,not_or] at hv
  obtain ⟨⟨⟨hn,_⟩,hw,hf⟩,hl⟩ := hv
  have hh : 3 ≤ G.degree v := by
    by_contra! h
    exact hl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have ht : T ⊆ T ∪ C ∪ (zeroRows G S ∪ F) ∪ low G :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  by_cases he : v ∈ S ∨ 2 ≤ cnt G v S
  · exact ((a.safe v hh he).resolve_left hn).trans (cnt_mono G v ht)
  push Not at he
  have ho : cnt G v S = 1 := by
    by_contra hz
    exact hw (mem_filter.mpr ⟨mem_univ _,hh,by omega,he.1⟩)
  have hy : v ∈ oneRows G S \ F := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hh,ho,he.1⟩,hf⟩
  obtain ⟨w,hw',hvw⟩ := hc v hy
  have hm : w ∈ T ∪ C ∪ (zeroRows G S ∪ F) ∪ low G := by
    rcases mem_union.mp hw' with e|e
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ e))
    · exact mem_union_left _ (mem_union_right _ e)
  have hne : w ≠ v := by
    intro e
    subst w
    simp only [mem_union] at hm
    tauto
  obtain ⟨hadj,hns⟩ := mem_sdiff.mp ((mem_insert.mp hvw).resolve_left hne)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T.filter (G.Adj v)).card from a.keep v hy)
  obtain ⟨hy,hvy⟩ := mem_filter.mp hy
  rw [← nbr_cnt]
  exact pair_hit (N := fun u => G.neighborFinset u) (x := v) hadj
    ((G.mem_neighborFinset _ _).mpr hvy) hm (ht hy) (fun e => hns (e.symm ▸ a.sub hy))

theorem Trim.patch {k : ℕ} (hk : 0 < k) :
    3*k*gamma G + 2*((zeroRows G S).card + ∑ v ∈ oneRows G S, min k (G.degree v)) ≤
    3*k*(T.card + (low G \ T).card + (zeroRows G S).card + (oneRows G S).card) +
    2*(pool G S).card + 2*(∑ v ∈ F, (min k (G.degree v) - 1)) := by
  let Y := oneRows G S
  let W := zeroRows G S
  have hf : W ∪ F ⊆ pool G S := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,a.forced h,mem_insert_self _ _⟩)
  have hs : ∀ x ∈ Y, options G S x ⊆ pool G S :=
    fun x hx => (subset_biUnion_of_mem (options G S) hx).trans subset_union_right
  obtain ⟨C,_,hc,hb⟩ := Pack.compulsory (J := Y \ F) hf
    (fun x hx => hs x (mem_sdiff.mp hx).1) (fun v _ => ⟨v,mem_insert_self _ _⟩) hk
  have hg := bound G (a.covers hc)
  have hw : (W ∪ F).card = W.card + F.card := forced_size G a.forced
  have hγ : gamma G ≤ T.card + C.card + (W.card + F.card) + (low G \ T).card := by
    have heq : T ∪ C ∪ (zeroRows G S ∪ F) ∪ low G =
        T ∪ C ∪ (W ∪ F) ∪ (low G \ T) := by
      ext x
      simp only [W,mem_union,mem_sdiff]
      tauto
    rw [heq] at hg
    apply hg.trans
    rw [← hw]
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  have he : Pack.mass (Y \ F) (options G S) k =
      ∑ v ∈ Y \ F, min k (G.degree v) :=
    sum_congr rfl fun x hx => by rw [option_size G (mem_sdiff.mp hx).1]
  have hy : F ⊆ Y := a.forced
  rw [he,hw,card_sdiff_of_subset hy] at hb
  have ha := sum_sdiff hy (f := fun x => min k (G.degree x))
  have h₁ : (∑ v ∈ F, (min k (G.degree v) - 1)) + F.card =
      ∑ v ∈ F, min k (G.degree v) := by
    conv_lhs => rhs; rw [show F.card = ∑ _v ∈ F, 1 by simp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv => Nat.sub_add_cancel (le_min hk ?_)
    have := (mem_filter.mp (a.forced hv)).2.1
    omega
  have h₂ : 3*k*(Y.card - F.card) + 3*k*F.card = 3*k*Y.card := by
    rw [← mul_add,Nat.sub_add_cancel (card_le_card hy)]
  have h₃ := Nat.mul_le_mul_left (3*k) hγ
  change 3*k*gamma G + 2*(W.card + ∑ v ∈ Y, min k (G.degree v)) ≤
    3*k*(T.card + (low G \ T).card + W.card + Y.card) +
    2*(pool G S).card + 2*(∑ v ∈ F, (min k (G.degree v) - 1))
  simp only [Nat.mul_add] at h₃ ⊢
  omega

end WoW389
#print axioms WoW389.Trim.patch
