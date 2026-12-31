import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A complete-product identity for arbitrary rational residue tests. -/
open Finset
namespace RankSieve

def modulus (S : Finset ℕ) := ∏ p ∈ S, p

theorem modulus_pos {S : Finset ℕ} (hp : ∀ p∈S, Nat.Prime p) : 0 < modulus S :=
  prod_pos fun p h => (hp p h).pos

theorem cop_mod {p : ℕ} (hp : Nat.Prime p) {S : Finset ℕ}
    (h : ∀ q∈S, Nat.Prime q) (hn : p∉S) : p.Coprime (modulus S) := by
  induction S using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q S hq ih =>
    rw [modulus,prod_insert hq]
    apply Nat.Coprime.mul_right
    · apply (Nat.coprime_primes hp (h q (mem_insert_self ..))).mpr
      rintro rfl
      exact hn (mem_insert_self ..)
    exact ih (fun i hi => h i (mem_insert_of_mem hi)) (fun e => hn (mem_insert_of_mem e))

theorem double_sum {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : a.Coprime b)
    (f g : ℕ → ℚ) :
    (∑ y ∈ range (a*b), f (y%a) * g (y%b)) =
    (∑ i∈range a, f i) * (∑ j∈range b, g j) := by
  rw [sum_mul_sum,←sum_product']
  apply sum_bij (fun x _ => (x%a,x%b))
  · intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha),mem_range.mpr (Nat.mod_lt _ hb)⟩
  · intro x hx y hy e
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    exact ((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1,h2⟩).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    refine ⟨_,mem_range.mpr (Nat.chineseRemainder_lt_mul h i j ha.ne' hb.ne'),?_⟩
    obtain ⟨hu,hv⟩ := (Nat.chineseRemainder h i j).property
    exact Prod.ext (Eq.trans hu (Nat.mod_eq_of_lt (mem_range.mp hi)))
      (Eq.trans hv (Nat.mod_eq_of_lt (mem_range.mp hj)))
  · intros; rfl

def test (f : ℕ → ℕ → ℚ) (S : Finset ℕ) (y : ℕ) :=
  ∏ p∈S, f p (y%p)

theorem test_mod (f : ℕ → ℕ → ℚ) (S : Finset ℕ) (y : ℕ) :
    test f S (y % modulus S) = test f S y := by
  apply prod_congr rfl
  intro p hp
  rw [Nat.mod_mod_of_dvd _ (show p ∣ modulus S from dvd_prod_of_mem _ hp)]

theorem complete {S : Finset ℕ} (hp : ∀ p∈S, Nat.Prime p) (f : ℕ → ℕ → ℚ) :
    (∑ y ∈ range (modulus S), test f S y) =
      ∏ p ∈ S, ∑ x ∈ range p, f p x := by
  induction S using Finset.induction_on with
  | empty => simp [test,modulus]
  | @insert p S h ih =>
    have hp' := hp p (mem_insert_self ..)
    have hs : ∀ i∈S, Nat.Prime i := fun i hi => hp i (mem_insert_of_mem hi)
    rw [prod_insert h,←ih hs,←double_sum hp'.pos (modulus_pos hs) (cop_mod hp' hs h),
      show modulus (insert p S)=p*modulus S from prod_insert h]
    apply sum_congr rfl
    intro y _
    rw [test_mod,test,prod_insert h]
    rfl

end RankSieve

#print axioms RankSieve.modulus_pos
#print axioms RankSieve.cop_mod
#print axioms RankSieve.double_sum
#print axioms RankSieve.test_mod
#print axioms RankSieve.complete
