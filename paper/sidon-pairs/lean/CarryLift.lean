import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Appending any linear encoding of the squared norm to a digit vector
prevents affine collinearities. The origin in the difference vectors
may be any one of the encoded points. -/

namespace SingerCarry.Lift

variable {A I J : Type*} [Fintype I] [Fintype J]

def square (x : I → ℚ) := ∑ i, x i ^ 2

structure Code (A I J : Type*) [Fintype I] [Fintype J] where
  digits : A → I → ℚ
  tag : A → J → ℚ
  weight : J → ℚ
  injective : Function.Injective digits
  recover : ∀ x, ∑ j, weight j * tag x j = square (digits x)

def Code.embed (C : Code A I J) (x : A) : I ⊕ J → ℚ :=
  Sum.elim (C.digits x) (C.tag x)

theorem positive {x y : I → ℚ} (hn : x ≠ y) : 0 < ∑ i, (x i - y i) ^ 2 := by
  have h : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm
      (pow_ne_zero _ (sub_ne_zero.mpr hi)))⟩

theorem identity {x y z : I → ℚ} {a b : ℚ} (hs : a+b=1)
    (h : ∀ i, z i = a*x i + b*y i) :
    a * square x + b * square y - square z =
      a*b * ∑ i, (x i - y i) ^ 2 := by
  simp only [square, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]
  linear_combination -(a*x i^2+b*y i^2) * hs

variable (C : Code A I J)

theorem inj : Function.Injective C.embed := by
  intro x y h
  exact C.injective (funext fun i => congrFun h (.inl i))

theorem no_line {x y z : A} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    {a b : ℚ} (hs : a + b = 1) (he : ∀ i, C.embed z i = a*C.embed x i + b*C.embed y i) :
    False := by
  have hd : ∀ i, C.digits z i = a*C.digits x i + b*C.digits y i := fun i => he (.inl i)
  have ht : ∀ j, C.tag z j = a*C.tag x j + b*C.tag y j := fun j => he (.inr j)
  have hr : square (C.digits z) = a*square (C.digits x) + b*square (C.digits y) := by
    rw [← C.recover, ← C.recover, ← C.recover, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ht j]
    ring
  have hz := identity hs hd
  rw [hr, sub_self] at hz
  have hp := positive (show C.digits x ≠ C.digits y from fun h => hxy (C.injective h))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hp.ne') with ha | hb
  · have hb : b = 1 := by simpa [ha] using hs
    exact hzy (C.injective (funext fun i => by rw [hd i, ha, hb]; ring))
  · have ha : a = 1 := by simpa [hb] using hs
    exact hzx (C.injective (funext fun i => by rw [hd i, ha, hb]; ring))

def shift (o x : A) (i : I ⊕ J) := C.embed x i - C.embed o i

theorem independent {o x y : A} (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y)
    {a b : ℚ} (he : ∀ i, a*shift C o x i + b*shift C o y i = 0) :
    a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra h
    apply no_line C hy hxy hx (a := -b/a) (b := 1-(-b/a)) (by ring)
    intro i
    have hh := he i
    unfold shift at hh
    field_simp
    linear_combination hh
  refine ⟨ha, ?_⟩
  by_contra hb
  apply hy
  apply inj C
  funext i
  have hh := he i
  rw [ha, zero_mul, zero_add] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hb)

theorem exponent_test {o x y z : A}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    {a b : ℚ} (he : ∀ i, shift C o z i = a*shift C o x i + b*shift C o y i) :
    a+b ≠ 1 := by
  intro hs
  apply no_line C hxy hzx hzy hs
  intro i
  have hh := he i
  unfold shift at hh
  linear_combination hh - C.embed o i * hs

#print axioms identity
#print axioms no_line
#print axioms independent
#print axioms exponent_test

end SingerCarry.Lift
