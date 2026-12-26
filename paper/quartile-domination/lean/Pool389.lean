import Grid389

/-! Finite convex combinations and their support. -/
open Finset
namespace WoW389.Lottery
noncomputable section

structure Pool (T : Type) where
  s : Finset T
  w : T → ℝ
  pos : ∀ i ∈ s, 0 < w i
  total : ∑ i ∈ s, w i = 1

namespace Pool
variable {T : Type} (B : Pool T)

def av (f : T → ℝ) := ∑ i ∈ B.s, B.w i * f i

theorem const (c : ℝ) : B.av (fun _ => c) = c := by
  rw [av,← sum_mul,B.total,one_mul]

theorem le {f g : T → ℝ} (h : ∀ i ∈ B.s, f i ≤ g i) : B.av f ≤ B.av g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (B.pos i hi).le

theorem eq {f g : T → ℝ} (h : ∀ i ∈ B.s, f i = g i) : B.av f = B.av g :=
  sum_congr rfl fun i hi => by rw [h i hi]

theorem sum {α : Type} (A : Finset α) (f : α → T → ℝ) :
    B.av (fun i => ∑ x ∈ A, f x i) = ∑ x ∈ A, B.av (f x) := by
  simp only [av,mul_sum]
  rw [sum_comm]

theorem scale (c : ℝ) (f : T → ℝ) : B.av (fun i => c*f i) = c*B.av f := by
  simp only [av,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem add (f g : T → ℝ) : B.av (fun i => f i + g i) = B.av f + B.av g := by
  simp only [av,mul_add,sum_add_distrib]

theorem sub (f g : T → ℝ) : B.av (fun i => f i - g i) = B.av f - B.av g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem zero {f : T → ℝ} (hf : ∀ i, 0 ≤ f i) (hz : B.av f = 0)
    {i : T} (hi : i ∈ B.s) : f i = 0 := by
  have h := single_le_sum (f := fun j => B.w j * f j)
    (fun j hj => mul_nonneg (B.pos j hj).le (hf j)) hi
  exact le_antisymm (nonpos_of_mul_nonpos_right (h.trans_eq hz) (B.pos i hi)) (hf i)

end Pool

variable {X : Type} [Fintype X]

def row (A : X → X → ℝ) (x : X) := ∑ y, A x y
def col (A : X → X → ℝ) (y : X) := ∑ x, A x y

structure Small (A : X → X → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ A x y
  rows : ∀ x, row A x ≤ 1
  cols : ∀ y, col A y ≤ 1

structure Rounded (A B : X → X → ℝ) : Prop extends Small B where
  discrete : ∀ x y, B x y = 0 ∨ B x y = 1
  zero : ∀ x y, A x y = 0 → B x y = 0
  tightRow : ∀ x, row A x = 1 → row B x = 1
  tightCol : ∀ y, col A y = 1 → col B y = 1

def Rounding : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → ℝ), Small A →
    ∃ (T : Type) (P : Pool T) (K : T → V → V → ℝ),
      (∀ i ∈ P.s, Rounded A (K i)) ∧
      ∀ x y, P.av (fun i => K i x y) = A x y

end
end WoW389.Lottery
