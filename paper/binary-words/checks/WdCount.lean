import WdAdjust
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A weighted Hamming ball covers all choices around the successful ones.
All counting estimates below use natural numbers only. -/
open Finset
namespace BinaryDictionary

def small_changes (M r : ℕ) :=
  (range M).powerset.filter (fun E => E.card ≤ r)

def successful (M : ℕ) :=
  (range M).powerset.filter (fun B => circuit M B=range (2*M))

theorem small_bound (s : ℕ) : (small_changes (32*s) s).card ≤ 2^(8*s) := by
  let S := range (32*s)
  let D := small_changes (32*s) s
  have e : ∑ t ∈ S.powerset, 16^(S \ t).card = (17:ℕ)^(32*s) := by
    have e := prod_add (fun _ : ℕ => (1:ℕ)) (fun _ => 16) S
    simpa only [prod_const,one_pow,one_mul,S,card_range] using e.symm
  have hh : D.card*16^(31*s) ≤ (17:ℕ)^(32*s) := by
    rw [← e,←Nat.nsmul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show D ⊆ S.powerset from filter_subset _ _))
    apply sum_le_sum
    intro t ht
    obtain ⟨hs,hc⟩ := mem_filter.mp ht
    have hj := card_sdiff_add_card_eq_card (mem_powerset.mp hs)
    rw [card_range] at hj
    exact Nat.pow_le_pow_right (by decide) (by unfold S;omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0<16^(31*s) from Nat.pow_pos (by decide))
  apply hh.trans
  rw [pow_mul,pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) s

theorem density_count {s : ℕ} (hs : 2^154 ≤ s) :
    2^(24*s) ≤ (successful (32*s)).card := by
  let M := 32*s
  have hm : 0<M := by unfold M;omega
  have hb : capacity M 128 ≤ 128*s := by
    unfold capacity M
    have := brief_bound (32*s) 128
    omega
  let B := successful M
  let D := small_changes M s
  have cover : (range M).powerset ⊆ (B ×ˢ D).image (fun t => patch t.1 t.2) := by
    intro A ha
    have hf : capacity M 128 ≤ points M 128 A+128*s := by omega
    obtain ⟨b,hb,hc,e,he,hd,ht⟩ := adjust hm (mem_powerset.mp ha) s hf
    exact mem_image.mpr ⟨(b,e),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr hb,hc⟩,mem_filter.mpr ⟨mem_powerset.mpr he,hd⟩⟩,ht⟩
  have h := (card_le_card cover).trans card_image_le
  rw [card_powerset,card_range,card_product] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (8*s))
  rw [←pow_add,show 24*s+8*s=M by unfold M;omega]
  exact h.trans (Nat.mul_le_mul_left _ (small_bound s))

end BinaryDictionary

#print axioms BinaryDictionary.small_bound
#print axioms BinaryDictionary.density_count
