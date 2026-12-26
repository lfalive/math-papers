import Quantiles
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

variable {S T B : Finset ℕ} {h c r : ℕ}

theorem by_size (hd : Disjoint T B) (ht : Works r T)
    (hb : ∀ i ∈ B, budget (B.card-1) T.card < (choices i).card) : Works r (T ∪ B) :=
  enough hd ht (fun i => (block_size r B T i).trans_lt (hb _ i.property))

theorem by_rich (ht : ∀ i ∈ S, expense c < (choices i).card) (hs : S.card ≤ c) :
    Works r S := by
  by_contra he
  let A (n : ℕ) := ∃ U : Finset ℕ, U.card=n ∧ U ⊆ S ∧ ¬Works r U
  have ha : ∃ n, A n := ⟨_,S,rfl,Subset.refl _,he⟩
  obtain ⟨U,hU,sub,hn⟩ := Nat.find_spec ha
  have hc : Critical r U := by
    refine ⟨hn,?_⟩
    intro V hv
    by_contra h
    exact Nat.find_min ha ((card_lt_card hv).trans_eq hU) ⟨V,rfl,hv.1.trans sub,h⟩
  have card := (card_le_card sub).trans hs
  obtain ⟨u,hu⟩ := critical_nonempty hc
  have hub : ({u} : Finset ℕ) ⊆ U := singleton_subset_iff.mpr hu
  obtain ⟨i,hi⟩ := critical_thin hc _ hub (singleton_nonempty _)
  have hh := hi.trans (block_size r {u} (U \ {u}) i)
  simp only [card_singleton,Nat.sub_self,budget,rawFee,Nat.choose_zero_succ,
    zero_mul,add_zero] at hh
  have hlt := ht _ (sub (hub i.property))
  exact hlt.not_ge (hh.trans (expense_le ((card_le_card sdiff_subset).trans card)))

theorem uniform (r : ℕ) (hs : S.card=c+h+1)
    (hbig : ∀ i ∈ S, budget h c < (choices i).card) : Works r S := by
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (show c ≤ S.card by omega)
  have hm : Works r T := by
    apply by_rich (c:=c) _ he.le
    intro i hi
    exact (show expense c ≤ budget h c from Nat.le_add_right _ _).trans_lt (hbig i (ht hi))
  have hb : (S \ T).card=h+1 := by rw [card_sdiff_of_subset ht,he,hs];omega
  have hg : ∀ i ∈ S \ T, budget ((S \ T).card-1) T.card < (choices i).card := by
    rw [hb,he,Nat.add_sub_cancel]
    exact fun _ hi => hbig _ (mem_sdiff.mp hi).1
  have hw := by_size (disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 hi) hm hg
  rwa [union_sdiff_of_subset ht] at hw

theorem six (r : ℕ) (hs : S.card=6) (hb : ∀ i ∈ S, 92 < (choices i).card) : Works r S :=
  uniform (h:=2) (c:=3) r hs hb

#print axioms by_size
#print axioms uniform
#print axioms six
end
end JointGrid.Multi
