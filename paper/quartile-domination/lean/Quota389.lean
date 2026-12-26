import Degrees389

/-! Hypergeometric counts with the sampled centre distinguished.
No independence assumption is made about the rows. -/
open Finset SimpleGraph
namespace WoW389.Quotas
open Pri.Arith WoW389.Tree

def ways (n i d u b k : ℕ) :=
  if b+k ≤ u then Lottery.choose d k * Lottery.choose (n-i-d) (u-b-k) else 0

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (v : V)

def cell (A : Finset V) (u b k : ℕ) :=
  (powersetCard u A).filter fun X => mark X v = b ∧ cnt G v X = k

theorem erase_size (A : Finset V) : A.card = (A.erase v).card + mark A v := by
  by_cases h : v ∈ A
  · rw [card_erase_of_mem h,show mark A v = 1 by simp [mark,h]]
    have := card_pos.mpr (show A.Nonempty from ⟨v,h⟩)
    omega
  · simp [mark,h]

theorem cnt_sub (A : Finset V) : A.filter (G.Adj v) ⊆ A.erase v := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  exact mem_erase.mpr ⟨h2.ne.symm,h1⟩

theorem cnt_size (A : Finset V) : mark A v + cnt G v A ≤ A.card := by
  have h : cnt G v A ≤ (A.erase v).card := card_le_card (cnt_sub G v A)
  have := erase_size v A
  omega

theorem cell_bound (A : Finset V) (u b k : ℕ) :
    (cell G v A u b k).card ≤ ways A.card (mark A v) (cnt G v A) u b k := by
  by_cases e : b+k ≤ u
  · rw [ways,ite_eq_left e,Lottery.choose_ok,Lottery.choose_ok]
    let L := fun X : Finset V => X.filter (G.Adj v)
    let R := fun X : Finset V => X.erase v \ L X
    have hr (X : Finset V) : (R X).card = X.card - mark X v - cnt G v X := by
      have h : X.card - mark X v = (X.erase v).card := by have := erase_size v X; omega
      rw [h]
      exact card_sdiff_of_subset (cnt_sub G v X)
    have hl : cnt G v A = (L A).card := rfl
    rw [← hr A,hl,← card_powersetCard,← card_powersetCard,← card_product]
    apply card_le_card_of_injOn (fun X => (L X,R X))
    · intro X hx
      obtain ⟨hx,hb,hk⟩ := mem_filter.mp hx
      obtain ⟨hs,hu⟩ := mem_powersetCard.mp hx
      refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨filter_subset_filter _ hs,hk⟩,
        mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro y hy
        obtain ⟨he,hn⟩ := mem_sdiff.mp hy
        obtain ⟨hne,hy⟩ := mem_erase.mp he
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hs hy⟩,fun hz =>
          hn (mem_filter.mpr ⟨hy,(mem_filter.mp hz).2⟩)⟩
      · change (R X).card = _
        rw [hr,hu,hb,hk]
    · intro X hx Y hy hh
      have hm : mark X v = mark Y v := (mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm
      have hL : L X = L Y := congrArg Prod.fst hh
      have hR : R X = R Y := congrArg Prod.snd hh
      have he : X.erase v = Y.erase v := by
        calc
          X.erase v = R X ∪ L X := (sdiff_union_of_subset (cnt_sub G v X)).symm
          _ = R Y ∪ L Y := by rw [hL,hR]
          _ = Y.erase v := sdiff_union_of_subset (cnt_sub G v Y)
      ext y
      by_cases hv : y=v
      · subst y
        by_cases h1 : v ∈ X <;> by_cases h2 : v ∈ Y <;> simp [mark,h1,h2] at hm ⊢
      · simpa [hv] using (Finset.ext_iff.mp he y)
  · have he : cell G v A u b k = ∅ := by
      refine eq_empty_of_forall_notMem fun X hx => ?_
      obtain ⟨hx,hb,hk⟩ := mem_filter.mp hx
      have h := cnt_size G v X
      rw [hb,hk,(mem_powersetCard.mp hx).2] at h
      exact e h
    rw [he,card_empty]
    exact Nat.zero_le _

theorem seed_fee [Fintype V] (X : Finset V) :
    S * gamma G ≤ Lottery.initial * X.card + ∑ y, B (mark X y) (cnt G y X) := by
  have h := mul_le_mul_of_nonneg_left (tree_bound G X) Spos.le
  rw [mul_add,← mul_assoc,show (S:ℝ)*(1-I) = (Lottery.initial:ℝ) from Lottery.init_eq.symm,
    mul_sum] at h
  simp_rw [due,mul_div_cancel₀ _ Spos.ne'] at h
  exact_mod_cast h

#print axioms cell_bound
#print axioms seed_fee
end WoW389.Quotas
