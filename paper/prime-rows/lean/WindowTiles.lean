import RowLevel
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
namespace PrimeRows.Tiles

def blocks (P : Finset ℕ) (H : ℕ) := P.image fun p => p/H
def part (P : Finset ℕ) (H b : ℕ) := P.filter fun p => p/H = b

/-- Every q can be relevant to at most two consecutive p-blocks. -/
def adj (N H q : ℕ) := Icc ((N-q)/H) ((N-q)/H+1)
def side (Q : Finset ℕ) (N H b : ℕ) := Q.filter fun q => b ∈ adj N H q ∧ b*H+q < N+H

theorem mark {N H p q : ℕ} (hh : 0 < H) (ha : N ≤ p+q) (hb : p+q < N+H) :
    p/H ∈ adj N H q := by
  rw [adj,mem_Icc]
  exact ⟨Nat.div_le_div_right (by omega), by
    rw [← Nat.add_div_right _ hh]
    exact Nat.div_le_div_right (by omega)⟩

theorem member {N H p q : ℕ} {Q : Finset ℕ} (hh : 0 < H) (ha : N ≤ p+q)
    (hb : p+q < N+H) (hq : q ∈ Q) : q ∈ side Q N H (p/H) :=
  mem_filter.mpr ⟨hq,mark hh ha hb,by have := Nat.div_mul_le_self p H;omega⟩

theorem sides {Q : Finset ℕ} {N H b q : ℕ} (hh : 0 < H) (h : q ∈ side Q N H b) :
    q ∈ Ico (N-(b*H+H)) (N-(b*H+H)+2*H) := by
  have hr := mem_Icc.mp (mem_filter.mp h).2.1
  have hub := (mem_filter.mp h).2.2
  have hlo := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_of_le hr.1)
  rw [Nat.succ_mul] at hlo
  rw [mem_Ico]
  omega

theorem tallies (B Q : Finset ℕ) (N H : ℕ) :
    (∑ b ∈ B, (side Q N H b).card) ≤ 2*Q.card := by
  have he : 2*Q.card = ∑ _ ∈ Q, (2:ℕ) := by simp [mul_comm]
  rw [he]
  simp only [side,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply le_trans (card_le_card (show (B.filter fun i => i ∈ adj N H q ∧ i*H+q < N+H) ⊆ adj N H q
    from fun _ hx => (mem_filter.mp hx).2.1))
  simp [adj,Nat.card_Icc]
  omega

#print axioms mark
#print axioms member
#print axioms sides
#print axioms tallies
end PrimeRows.Tiles
