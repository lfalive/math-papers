import Slots389

/-! Any supported permutation in the enlarged matrix yields a legal integral flow. -/
open Finset
namespace WoW389.Lottery
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → ℝ}
  {K : Node V → Node V → ℝ}

def flow (K : Node V → Node V → ℝ) (x y : V) :=
  1 - K (.inr (x,y)) (.inr (x,y))

namespace Rounded

theorem integral (h : Rounded (slots A) K) (x y : V) :
    flow K x y = 0 ∨ flow K x y = 1 := by
  rw [flow]
  rcases h.discrete (.inr (x,y)) (.inr (x,y)) with h|h <;> simp [h]

theorem ll (h : Rounded (slots A) K) (a b : V × Bool) :
    K (.inl a) (.inl b) = 0 := h.zero _ _ rfl

theorem lr (h : Rounded (slots A) K) (x y z : V) (i : Bool) :
    K (.inl (x,i)) (.inr (y,z)) =
      if y=x then K (.inl (x,i)) (.inr (x,z)) else 0 := by
  split
  · subst y; rfl
  · apply h.zero; simp_all only [slots,↓reduceIte]

theorem rl (h : Rounded (slots A) K) (x y z : V) (i : Bool) :
    K (.inr (x,y)) (.inl (z,i)) =
      if z=y then K (.inr (x,y)) (.inl (y,i)) else 0 := by
  split
  · subst z; rfl
  · apply h.zero; simp_all only [slots,↓reduceIte]

theorem rr (h : Rounded (slots A) K) (a b : V × V) :
    K (.inr a) (.inr b) = if b=a then K (.inr a) (.inr a) else 0 := by
  split
  · subst b; rfl
  · apply h.zero; simp_all only [slots,↓reduceIte]

def lift (K : Node V → Node V → ℝ) : Node V → Node V → ℝ
| .inl _, .inl _ => 0
| .inl (x,i), .inr (y,z) => if y=x then K (.inl (x,i)) (.inr (x,z)) else 0
| .inr (x,y), .inl (z,i) => if z=y then K (.inr (x,y)) (.inl (y,i)) else 0
| .inr a, .inr b => if b=a then K (.inr a) (.inr a) else 0

theorem as_lift (h : Rounded (slots A) K) : K = lift K := by
  funext a b
  rcases a with ⟨x,i⟩|⟨x,y⟩ <;> rcases b with ⟨z,j⟩|⟨z,t⟩
  · exact h.ll _ _
  · exact h.lr _ _ _ _
  · exact h.rl _ _ _ _
  · exact h.rr _ _

theorem enter (h : Rounded (slots A) K) (x y : V) :
    flow K x y = K (.inl (x,true)) (.inr (x,y)) + K (.inl (x,false)) (.inr (x,y)) := by
  have e := h.tightCol _ (col_buffer A (x,y))
  rw [h.as_lift,col,Fintype.sum_sum_type] at e
  simp [lift,Fintype.sum_prod_type] at e
  unfold flow
  linarith only [e]

theorem leave (h : Rounded (slots A) K) (x y : V) :
    flow K x y = K (.inr (x,y)) (.inl (y,true)) + K (.inr (x,y)) (.inl (y,false)) := by
  have e := h.tightRow _ (row_buffer A (x,y))
  rw [h.as_lift,row,Fintype.sum_sum_type] at e
  simp [lift,Fintype.sum_prod_type] at e
  unfold flow
  linarith only [e]

theorem sumRow (h : Rounded (slots A) K) (x : V) (i : Bool) :
    row K (.inl (x,i)) = ∑ y, K (.inl (x,i)) (.inr (x,y)) := by
  conv_lhs => rw [h.as_lift]
  rw [row,Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type,lift]

theorem sumCol (h : Rounded (slots A) K) (y : V) (i : Bool) :
    col K (.inl (y,i)) = ∑ x, K (.inr (x,y)) (.inl (y,i)) := by
  conv_lhs => rw [h.as_lift]
  rw [col,Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type,lift]

theorem row_flow (h : Rounded (slots A) K) (x : V) :
    row (flow K) x = row K (.inl (x,true)) + row K (.inl (x,false)) := by
  rw [row,h.sumRow,h.sumRow]
  simp_rw [h.enter,sum_add_distrib]

theorem col_flow (h : Rounded (slots A) K) (y : V) :
    col (flow K) y = col K (.inl (y,true)) + col K (.inl (y,false)) := by
  rw [col,h.sumCol,h.sumCol]
  simp_rw [h.leave,sum_add_distrib]


theorem off (h : Rounded (slots A) K) (x y : V) (ha : A x y = 0) :
    flow K x y = 0 := by
  rw [h.enter,h.zero _ _ (by simp [slots,ha]),h.zero _ _ (by simp [slots,ha]),zero_add]

theorem low_row (h : Rounded (slots A) K) {x : V} (hx : row A x ≤ 1) :
    row (flow K) x ≤ 1 := by
  rw [h.row_flow,h.sumRow]
  simp_rw [h.zero (.inl (x,true)) (.inr (x,_)) (by simp [slots,share,hx]),sum_const_zero,zero_add]
  exact h.rows _

theorem high_row (h : Rounded (slots A) K) {x : V} (hx : 1 ≤ row A x) :
    1 ≤ row (flow K) x := by
  have e : row (slots A) (.inl (x,false)) = 1 := by
    rw [row_slot]
    rcases hx.eq_or_lt with he|he
    · simp [share,← he]
    · simp [share,he.not_ge,inv_mul_cancel₀ (zero_lt_one.trans he).ne']
  rw [h.row_flow,h.tightRow _ e]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => h.nn _ _)

theorem bound_row (h : Rounded (slots A) K) (x : V) :
    row (flow K) x ≤ 2 := by
  rw [h.row_flow]
  linarith only [h.rows (.inl (x,true)),h.rows (.inl (x,false))]

theorem bound_col (h : Rounded (slots A) K) (x : V) :
    col (flow K) x ≤ 2 := by
  rw [h.col_flow]
  linarith only [h.cols (.inl (x,true)),h.cols (.inl (x,false))]

end Rounded

structure Balanced (A M : V → V → ℝ) : Prop where
  integral : ∀ x y, M x y = 0 ∨ M x y = 1
  off : ∀ x y, A x y = 0 → M x y = 0
  rows : ∀ x, row M x ≤ 2
  cols : ∀ y, col M y ≤ 2
  low : ∀ x, row A x ≤ 1 → row M x ≤ 1
  high : ∀ x, 1 ≤ row A x → 1 ≤ row M x

theorem balance (round : Rounding) (ha : Fractional A) :
    ∃ (T : Type) (B : Pool T) (K : T → V → V → ℝ),
      (∀ i ∈ B.s, Balanced A (K i)) ∧
      ∀ x y, B.av (fun i => K i x y) = A x y := by
  obtain ⟨T,B,K,h,hm⟩ := round _ _ (slots_small ha)
  refine ⟨T,B,fun i => flow (K i),?_,?_⟩
  · intro i hi
    have g := h i hi
    exact ⟨g.integral,g.off,g.bound_row,g.bound_col,fun _ => g.low_row,fun _ => g.high_row⟩
  · intro x y
    rw [show (fun i => flow (K i) x y) =
        (fun i => 1 - K i (.inr (x,y)) (.inr (x,y))) from rfl,
      B.sub,B.const,hm,slots]
    simp

#print axioms balance
end
end WoW389.Lottery
