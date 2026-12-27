import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Counting progressions with both endpoints included. -/
namespace PrimeLaw.Sift
open Finset

def strip (x m c : ℕ) := (range (x+1)).filter fun n => n ≡ c [MOD m]

lemma mem_strip {x m c n : ℕ} : n ∈ strip x m c ↔ n ≤ x ∧ n ≡ c [MOD m] := by
  simp [strip,Nat.lt_succ_iff]

lemma strip_mul {m n : ℕ} (hc : m.Coprime n) (x a b : ℕ) :
    ∃ c : ℕ, strip x m a ∩ strip x n b = strip x (m*n) c := by
  obtain ⟨c,h,k⟩ := Nat.chineseRemainder hc a b
  use c
  ext i
  rw [mem_inter,mem_strip,mem_strip,mem_strip,← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun ⟨⟨hi,u⟩,_,v⟩ => ⟨hi,u.trans h.symm,v.trans k.symm⟩,
    fun ⟨hi,u,v⟩ => ⟨⟨hi,u.trans h⟩,hi,v.trans k⟩⟩

lemma count_strip {m : ℕ} (hm : 0 < m) (x a : ℕ) :
    x / m ≤ (strip x m a).card ∧ (strip x m a).card ≤ x / m + 1 := by
  constructor
  · rw [← card_range (x/m)]
    apply card_le_card_of_injOn (fun i => a%m + m*i)
    · intro i hi
      have hi' : i+1 ≤ x/m := mem_range.mp hi
      have hb := (Nat.le_div_iff_mul_le hm).mp hi'
      rw [Nat.mul_comm, Nat.mul_add, mul_one] at hb
      apply mem_strip.mpr
      exact ⟨by change a%m + m*i ≤ x; have := Nat.mod_lt a hm; omega, by unfold Nat.ModEq; simp⟩
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  · rw [← card_range (x/m+1)]
    apply card_le_card_of_injOn (fun i => i/m)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_strip.mp hi).1))
    · intro i hi j hj h
      have h₀ : i%m = j%m := ((mem_strip.mp hi).2).trans (mem_strip.mp hj).2.symm
      change i/m = j/m at h
      have h₁ := Nat.mod_add_div i m
      rw [h₀,h,Nat.mod_add_div] at h₁
      exact h₁.symm

lemma strip_error {m : ℕ} (hm : 0 < m) (x a : ℕ) :
    |((strip x m a).card:ℝ) - (x:ℝ)/m| ≤ 1 := by
  obtain ⟨hl,hu⟩ := count_strip hm x a
  have h : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : (((strip x m a).card:ℝ) + 1)*m ≥ (x:ℝ) := by
    have ht : x < ((strip x m a).card + 1)*m :=
      (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_of_le hl)
    exact_mod_cast ht.le
  have h₂ : ((strip x m a).card:ℝ)*m ≤ (x:ℝ)+m := by
    have ht := Nat.mul_le_mul_right m hu
    rw [Nat.add_mul,one_mul] at ht
    exact_mod_cast ht.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  rw [abs_le]
  constructor
  · rw [le_sub_comm, sub_neg_eq_add]
    exact (div_le_iff₀ h).mpr h₁
  · rw [sub_le_comm, le_div_iff₀ h]
    linarith

end PrimeLaw.Sift
