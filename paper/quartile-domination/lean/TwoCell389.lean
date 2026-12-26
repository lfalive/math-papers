import Quota389

/-! The sum of row charges over two class quotas. -/
open Finset SimpleGraph
namespace WoW389.Quotas
open Pri.Arith WoW389.Tree

def multCost (a b : ℕ) := if a=0 then 0 else a*b

theorem mult_eq (a b : ℕ) : multCost a b = a*b := by
  unfold multCost
  split
  · next h => rw [h,zero_mul]
  · rfl

def expense (a n i o h g y u z : ℕ) :=
  acc (fun b =>
    acc (fun j =>
      multCost (ways a i h y (b*i) j)
        (acc (fun k => multCost (ways n o g u (b*o) k) (B b (z+j+k))) (u+1))) (y+1)) 2

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
variable {A C : Finset V}

def picks (A C : Finset V) (y u : ℕ) := powersetCard y A ×ˢ powersetCard u C
def kind (p : Finset V × Finset V) := (mark (p.1∪p.2) v,cnt G v p.1,cnt G v p.2)

theorem mark_left {X Y : Finset V} (hd : Disjoint A C) (hx : X ⊆ A) (hy : Y ⊆ C) :
    mark X v = mark (X∪Y) v * mark A v := by
  by_cases ha : v ∈ A
  · have hn : v ∉ Y := fun h => Finset.disjoint_left.mp hd ha (hy h)
    simp [mark,ha,hn]
  · have hn : v ∉ X := fun h => ha (hx h)
    simp [mark,ha,hn]

theorem kind_sub (hd : Disjoint A C) (y u b j k : ℕ) :
    ((picks A C y u).filter fun p => kind G v p = (b,j,k)) ⊆
      cell G v A y (b*mark A v) j ×ˢ cell G v C u (b*mark C v) k := by
  intro p hp
  obtain ⟨h,hk⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have hx' := (mem_powersetCard.mp hx).1
  have hy' := (mem_powersetCard.mp hy).1
  simp only [kind,Prod.mk.injEq] at hk
  have hm := mark_left v hd hx' hy'
  have hn := mark_left v hd.symm hy' hx'
  rw [hk.1] at hm
  rw [union_comm,hk.1] at hn
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,hm,hk.2.1⟩,mem_filter.mpr ⟨hy,hn,hk.2.2⟩⟩

theorem sum_two (hd : Disjoint A C) (y u z : ℕ) :
    ∑ p ∈ picks A C y u, B (mark (p.1 ∪ p.2) v) (z+cnt G v p.1+cnt G v p.2) ≤
      expense A.card C.card (mark A v) (mark C v) (cnt G v A) (cnt G v C) y u z := by
  have ht : ∀ p ∈ picks A C y u,
      kind G v p ∈ range 2 ×ˢ range (y+1) ×ˢ range (u+1) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have h1 := cnt_size G v p.1
    have h2 := cnt_size G v p.2
    rw [(mem_powersetCard.mp hx).2] at h1
    rw [(mem_powersetCard.mp hy).2] at h2
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr
      ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩
    · change mark _ _ < 2
      unfold mark
      split <;> decide
    · change cnt G v p.1 < y+1
      omega
    · change cnt G v p.2 < u+1
      omega
  let f := fun q : ℕ × ℕ × ℕ => B q.1 (z+q.2.1+q.2.2)
  change ∑ p ∈ picks A C y u, f (kind G v p) ≤ _
  rw [← sum_fiberwise_of_maps_to' ht f,expense]
  simp only [sum_product,acc_eq,mult_eq,mul_sum]
  refine sum_le_sum fun b _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  rw [sum_const,smul_eq_mul,← mul_assoc]
  apply Nat.mul_le_mul_right
  refine (card_le_card (kind_sub G v hd y u b j k)).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (cell_bound G v _ _ _ _) (cell_bound G v _ _ _ _)

#print axioms sum_two
end WoW389.Quotas
