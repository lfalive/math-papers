import Pool389

/-! A two-slot encoding of each vertex and one buffer for each possible edge. -/
open Finset
namespace WoW389.Lottery
noncomputable section

abbrev Node (V : Type) := (V × Bool) ⊕ (V × V)

def share (z : ℝ) (i : Bool) :=
  if i then (if z ≤ 1 then 0 else 1-1/z) else if z ≤ 1 then 1 else 1/z

theorem share_mem (z : ℝ) (i : Bool) : 0 ≤ share z i := by
  by_cases h : z ≤ 1
  · cases i <;> simp [share,h]
  · have hz := lt_of_not_ge h
    have hp : 0 < z := zero_lt_one.trans hz
    cases i <;> simp [share,h,hp.le,inv_le_one_of_one_le₀ hz.le]

theorem share_add (z : ℝ) : share z true + share z false = 1 := by
  simp only [share,↓reduceIte,Bool.false_eq_true]
  split <;> ring

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → ℝ}

structure Fractional (A : V → V → ℝ) : Prop where
  range : ∀ x y, 0 ≤ A x y ∧ A x y ≤ 1
  rows : ∀ x, row A x ≤ 2
  cols : ∀ y, col A y ≤ 2

def slots (A : V → V → ℝ) : Node V → Node V → ℝ
| .inl _, .inl _ => 0
| .inl (x,i), .inr (y,z) => if y=x then share (row A x) i * A x z else 0
| .inr (x,y), .inl (z,_) => if z=y then A x y / 2 else 0
| .inr e, .inr f => if f=e then 1-A e.1 e.2 else 0

theorem row_slot (A : V → V → ℝ) (x : V) (i : Bool) :
    row (slots A) (.inl (x,i)) = share (row A x) i * row A x := by
  rw [row,Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type,slots,row,mul_sum]

theorem col_slot (A : V → V → ℝ) (x : V) (i : Bool) :
    col (slots A) (.inl (x,i)) = col A x / 2 := by
  rw [col,Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type,slots,col,div_eq_mul_inv,← sum_mul]

theorem row_buffer (A : V → V → ℝ) (e : V × V) : row (slots A) (.inr e) = 1 := by
  obtain ⟨x,y⟩ := e
  rw [row,Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type,slots,sum_add_distrib]

theorem col_buffer (A : V → V → ℝ) (e : V × V) : col (slots A) (.inr e) = 1 := by
  obtain ⟨x,y⟩ := e
  rw [col,Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type,slots]
  linarith only [congrArg (fun r => r * A x y) (share_add (row A x))]

theorem slots_small (h : Fractional A) : Small (slots A) := by
  constructor
  · rintro (⟨x,i⟩|⟨x,y⟩) (⟨z,j⟩|⟨z,t⟩)
    · exact le_rfl
    · rw [slots]
      split
      · exact mul_nonneg (share_mem _ _) (h.range _ _).1
      · exact le_rfl
    · rw [slots]
      split
      · exact div_nonneg (h.range _ _).1 (by norm_num)
      · exact le_rfl
    · rw [slots]
      split
      · exact sub_nonneg.mpr (h.range _ _).2
      · exact le_rfl
  · rintro (⟨x,i⟩|e)
    · rw [row_slot]
      by_cases hz : row A x ≤ 1
      · cases i <;> simp [share,hz]
      · have hp : 0 < row A x := zero_lt_one.trans (lt_of_not_ge hz)
        cases i <;> simp [share,hz,sub_mul,inv_mul_cancel₀ hp.ne']
        linarith only [h.rows x]
    · exact (row_buffer _ _).le
  · rintro (⟨x,i⟩|e)
    · rw [col_slot]; linarith only [h.cols x]
    · exact (col_buffer _ _).le

#print axioms slots_small
end
end WoW389.Lottery
