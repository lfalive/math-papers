import Cases389

/-! Uniform sampling within a class and convolution across disjoint classes. -/
open Finset SimpleGraph
namespace WoW389.Probe
open Pri.Arith Shape

structure Batch (V : Type) where
  I : Type
  slots : Finset I
  pull : I → Finset V

namespace Batch
variable {V : Type} [DecidableEq V]
def empty (V : Type) : Batch V := ⟨Unit,{()},fun _ => ∅⟩
def draw (A : Finset V) (k : ℕ) : Batch V := ⟨Finset V,powersetCard k A,id⟩
abbrev join (X Y : Batch V) : Batch V :=
  ⟨X.I × Y.I, X.slots ×ˢ Y.slots,fun p => X.pull p.1 ∪ Y.pull p.2⟩
def mass (X : Batch V) := X.slots.card
def Good (X : Batch V) (P : Finset V → Prop) := ∀ x ∈ X.slots, P (X.pull x)
def Separate (X Y : Batch V) :=
  ∀ x ∈ X.slots, ∀ y ∈ Y.slots, Disjoint (X.pull x) (Y.pull y)

theorem mass_join (X Y : Batch V) : (join X Y).mass = X.mass * Y.mass :=
  card_product _ _
omit [DecidableEq V] in
theorem mass_draw (A : Finset V) (k : ℕ) : (draw A k).mass = Lottery.choose A.card k := by
  rw [Lottery.choose_ok]
  exact card_powersetCard _ _

theorem good_join {X Y : Batch V} {P Q R : Finset V → Prop}
    (h1 : X.Good P) (h2 : Y.Good Q) (h : ∀ A B, P A → Q B → R (A∪B)) :
    (join X Y).Good R := by
  rintro ⟨x,y⟩ hyp
  obtain ⟨hx,hy⟩ := mem_product.mp hyp
  exact h _ _ (h1 _ hx) (h2 _ hy)

omit [DecidableEq V] in
theorem good_draw (A : Finset V) (k : ℕ) :
    (draw A k).Good (fun X => X ⊆ A ∧ X.card = k) :=
  fun _ hx => mem_powersetCard.mp hx

variable (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)

def on (X : Batch V) (k : ℕ) := X.slots.filter fun i => v ∉ X.pull i ∧ cnt G v (X.pull i) = k
def Pair (X : Batch V) (w : Duo) :=
  (X.on G v 0).card ≤ w.1 ∧ (X.on G v 1).card ≤ w.2

theorem cnt_union {A B : Finset V} (h : Disjoint A B) :
    cnt G v (A ∪ B) = cnt G v A + cnt G v B := by
  rw [cnt,filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

theorem Pair.join {X Y : Batch V} {a b : Duo}
    (h : X.Pair G v a) (k : Y.Pair G v b) (hd : X.Separate Y) :
    (X.join Y).Pair G v (con a b) := by
  let := Classical.typeDecidableEq (X.I × Y.I)
  have ha (t : ℕ) (p : X.I × Y.I) (hp : p ∈ (X.join Y).on G v t) :
      ∃ i j, p.1 ∈ X.on G v i ∧ p.2 ∈ Y.on G v j ∧ i+j=t := by
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h1
    exact ⟨_,_,mem_filter.mpr ⟨hx,fun he => h2 (mem_union_left _ he),rfl⟩,
      mem_filter.mpr ⟨hy,fun he => h2 (mem_union_right _ he),rfl⟩,
      (cnt_union G v (hd _ hx _ hy)).symm.trans h3⟩
  constructor
  · have hsub : (X.join Y).on G v 0 ⊆ (X.on G v 0) ×ˢ (Y.on G v 0) := by
      intro p hp
      obtain ⟨i,j,hx,hy,he⟩ := ha 0 p hp
      obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp he
      exact mem_product.mpr ⟨hx,hy⟩
    exact (card_le_card hsub).trans ((card_product _ _).le.trans (Nat.mul_le_mul h.1 k.1))
  · have hsub : (X.join Y).on G v 1 ⊆ (X.on G v 1) ×ˢ (Y.on G v 0) ∪
        (X.on G v 0) ×ˢ (Y.on G v 1) := by
      intro p hp
      obtain ⟨i,j,hx,hy,he⟩ := ha 1 p hp
      rcases (show i=1 ∧ j=0 ∨ i=0 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ (mem_product.mpr ⟨hx,hy⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨hx,hy⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_product,card_product]
    exact Nat.add_le_add (Nat.mul_le_mul h.2 k.1) (Nat.mul_le_mul h.1 k.2)

theorem pair_empty : (empty V).Pair G v (1,0) := by
  simp [Pair,on,empty,cnt]
  rfl

theorem pair_draw (A : Finset V) (k : ℕ) :
    (draw A k).Pair G v (two (A.erase v).card (cnt G v A) k) := by
  let B := A.filter (G.Adj v)
  let C := A.erase v \ B
  have hB : B ⊆ A.erase v := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨h2.ne.symm,h1⟩
  have hC : C.card = (A.erase v).card - cnt G v A := card_sdiff_of_subset hB
  have hc (x : V) (hx : x ∈ A) (hv : x ≠ v) (hn : ¬ G.Adj v x) : x ∈ C :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv,hx⟩,fun h => hn (mem_filter.mp h).2⟩
  simp only [Pair,on,draw,id_eq,two,Lottery.choose_ok,← hC]
  constructor
  · have sub : ((powersetCard k A).filter fun X => v ∉ X ∧ cnt G v X = 0) ⊆
        powersetCard k C := by
      intro X hX
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hX
      obtain ⟨hs,ht⟩ := mem_powersetCard.mp h1
      refine mem_powersetCard.mpr ⟨?_,ht⟩
      intro x hx
      refine hc _ (hs hx) (fun he => h2 (he ▸ hx)) fun hadj => ?_
      exact (Nat.ne_of_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hadj⟩⟩)) h3
    exact (card_le_card sub).trans (card_powersetCard _ _).le
  · by_cases h0 : k=0
    · simp [h0,cnt]
    rw [ite_eq_right h0]
    let extra := fun x => (powersetCard (k-1) C).image (insert x)
    have sub : ((powersetCard k A).filter fun X => v ∉ X ∧ cnt G v X = 1) ⊆
        B.biUnion extra := by
      intro X hX
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hX
      obtain ⟨hs,ht⟩ := mem_powersetCard.mp h1
      obtain ⟨y,hy⟩ := card_eq_one.mp h3
      have hb : y ∈ X.filter (G.Adj v) := hy.symm ▸ mem_singleton_self _
      obtain ⟨hyX,hvy⟩ := mem_filter.mp hb
      refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hs hyX,hvy⟩,?_⟩
      refine mem_image.mpr ⟨X.erase y,mem_powersetCard.mpr ⟨?_,by
        rw [card_erase_of_mem hyX,ht]⟩,insert_erase hyX⟩
      intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      refine hc _ (hs hx) (fun he => h2 (he ▸ hx)) fun hadj => hne ?_
      exact mem_singleton.mp (hy ▸ mem_filter.mpr ⟨hx,hadj⟩)
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    have hb := sum_le_sum (s := B) (f := fun x => (extra x).card)
      (g := fun _ => (powersetCard (k-1) C).card) (fun x _ => card_image_le)
    rw [sum_const,smul_eq_mul,card_powersetCard] at hb
    exact hb

end Batch
end WoW389.Probe
