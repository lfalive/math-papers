import QuotaCost389

/-! Summing over a quota plan, and pricing two plans jointly. -/
open Finset SimpleGraph
namespace WoW389.Quotas
open Pri.Arith WoW389.Tree

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {z : V} {n : ℕ} {p : Plan}

theorem per_vertex (hn : Fintype.card V = n) (hz : G.degree z = 3) (hp : p.x ≤ 1)
    (v : V) (hv : v ≠ z) :
    ∑ q ∈ picks (G.neighborFinset z) (rest G z) p.y p.u,
      B (mark (seed z p.x q) v) (cnt G v (seed z p.x q)) ≤
      charge n p (G.degree v) (hit G z v) (around G z v) := by
  obtain ⟨_,_,he,_⟩ := row_structure G hz v hv
  have hy : G.degree v - hit G z v - around G z v = beyond G z v := by omega
  have h := sum_two G v (separate G z) p.y p.u (p.x*hit G z v)
  rw [card_neighborFinset_eq_degree,hz,complement_size G hz,hn,mark_rest G v hv] at h
  rw [charge,hy]
  refine le_trans ?_ h
  refine le_of_eq (sum_congr rfl ?_)
  intro q hq
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  rw [seed_mark v hv,seed_count G hp v (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hy).1]

theorem per_plan (hn : Fintype.card V = n) (hz : G.degree z = 3) (hp : p.x ≤ 1) :
    copies n p * (S * gamma G) ≤ copies n p * fixed p +
      ∑ v ∈ univ.erase z, charge n p (G.degree v) (hit G z v) (around G z v) := by
  let W := picks (G.neighborFinset z) (rest G z) p.y p.u
  have hw : W.card = copies n p := by
    rw [copies,Lottery.choose_ok,Lottery.choose_ok]
    unfold W picks
    rw [card_product,card_powersetCard,card_powersetCard,card_neighborFinset_eq_degree,hz,
      complement_size G hz,hn]
  let f := fun q v => B (mark (seed z p.x q) v) (cnt G v (seed z p.x q))
  have h : ∀ q ∈ W, S * gamma G ≤ fixed p + ∑ v ∈ univ.erase z, f q v := by
    intro q hq
    have hu := seed_fee G (seed z p.x q)
    rw [seed_size hp (separate G z) (by simp) (root_out G z) hq,
      ← add_sum_erase _ _ (mem_univ z),root_cost G hp hq,← add_assoc] at hu
    exact hu
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hw,sum_comm] at hs
  exact hs.trans (Nat.add_le_add_left
    (sum_le_sum fun v hv => per_vertex G hn hz hp v (mem_erase.mp hv).1) _)

namespace Scheme
variable (s : Scheme)

theorem together (hn : Fintype.card V = s.n) (hz : G.degree z = 3) :
    s.total * (S * gamma G) ≤ s.paid +
      ∑ v ∈ univ.erase z, s.value (G.degree v) (hit G z v) (around G z v) := by
  have hl := Nat.mul_le_mul_left s.leftWeight
    (per_plan G hn hz (p := s.left) (show 0 ≤ 1 by decide))
  have hr := Nat.mul_le_mul_left s.rightWeight
    (per_plan G hn hz (p := s.right) (show 1 ≤ 1 by decide))
  have h := Nat.add_le_add hl hr
  simp only [mul_add,mul_sum] at h
  rw [add_add_add_comm,← sum_add_distrib] at h
  rw [total,add_mul,mul_assoc,mul_assoc]
  exact h

theorem fee_sum (hn : Fintype.card V = s.n) (hm : mult G = s.m)
    (ha : (low G).card = s.a) (hz : G.degree z = 3) :
    (∑ v ∈ univ.erase z, s.priceAt (G.degree v)) + s.price 3 ≤ s.money := by
  have ht : ∀ v ∈ univ, G.degree v ∈ range s.n := fun v _ => by
    rw [← hn]; exact mem_range.mpr (degree_lt_card_verts _)
  have hf : ∑ v, s.price (G.degree v) ≤ s.m*acc s.price s.n := by
    rw [← sum_fiberwise_of_maps_to' ht s.price,acc_eq,mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [sum_const,smul_eq_mul,← hm]
    exact Nat.mul_le_mul_right _ (freq_le G d)
  have he : (∑ v ∈ univ.erase z, s.price (G.degree v)) + s.price 3 ≤ s.m*acc s.price s.n := by
    rw [← sum_erase_add _ _ (mem_univ z),hz] at hf
    exact hf
  have hl : (∑ v ∈ univ.erase z, if G.degree v ≤ 2 then s.lowFee else 0) ≤ s.a*s.lowFee := by
    rw [← sum_filter,sum_const,smul_eq_mul,← ha]
    exact Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (subset_univ _)))
  simp only [priceAt,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ z),
    card_univ,hn,money]
  omega

theorem bound (hn : Fintype.card V = s.n) (hm : mult G = s.m)
    (ha : (low G).card = s.a) (hz : G.degree z = 3) (hc : s.covers 0 s.n)
    (hp : s.affordable) : gamma G < s.goal := by
  have hr : ∀ v ∈ univ.erase z,
      s.value (G.degree v) (hit G z v) (around G z v) ≤ s.total*s.priceAt (G.degree v) := by
    intro v hv
    obtain ⟨hi,hh,he,hk⟩ := row_structure G hz v (mem_erase.mp hv).1
    have hd : G.degree v < s.n := hn ▸ degree_lt_card_verts _
    exact s.price_bound (s.ready hc hd) hi hh (by omega) (by omega)
  have hs := sum_le_sum hr
  rw [← mul_sum] at hs
  have ht := (s.together G hn hz).trans (Nat.add_le_add_left hs _)
  have hu := Nat.mul_le_mul_left s.total (s.fee_sum G hn hm ha hz)
  unfold affordable at hp
  rw [mul_add] at hu hp
  have : s.total * (S * gamma G) < s.total * (S * s.goal) := by omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left this)

#print axioms bound
end Scheme
end WoW389.Quotas
