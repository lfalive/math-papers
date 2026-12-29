import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace DigitWindow
open Finset
variable {n : ℕ}

def changeBits (x : Fin n → Bool) (i : Fin n) : Bool :=
  if h : 0 < i.val then xor (x ⟨i.val-1,by omega⟩) (x i) else x i

theorem changes_injective : Function.Injective (changeBits (n:=n)) := by
  intro x y h
  funext i
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => simpa [changeBits] using congrFun h ⟨0,hi⟩
  | succ i ih =>
    have hh := congrFun h ⟨i+1,hi⟩
    have he := ih (by omega)
    simp only [changeBits, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, he] at hh
    cases hy : y ⟨i,by omega⟩ <;> simp [hy] at hh <;> exact hh

theorem flag_sum (s : Finset (Fin n)) (r : ℝ) :
    ∑ x : Fin n → Bool, r ^ (s.filter (fun i => x i)).card =
      (1+r)^s.card * 2^(n-s.card) := by
  let f := fun (i : Fin n) (z : Bool) => if i ∈ s then (if z then r else 1) else 1
  have hj (x : Fin n → Bool) : r ^ (s.filter (fun i => x i)).card = ∏ i, f i (x i) := by
    unfold f
    rw [prod_ite_mem,univ_inter,← prod_filter,prod_const]
  simp_rw [hj]
  rw [← Fintype.prod_sum f]
  have hi (i : Fin n) : ∑ z, f i z = if i ∈ s then (1+r) else 2 := by
    rw [Fintype.sum_bool]
    by_cases h : i ∈ s <;> simp [f,h] <;> ring
  simp_rw [hi]
  rw [prod_ite,prod_const,prod_const]
  have hs : univ.filter (fun i => i ∈ s) = s := by ext; simp
  have ht := card_filter_add_card_filter_not (s:=univ) (fun i => i ∈ s)
  rw [hs,card_univ,Fintype.card_fin] at ht
  rw [hs,show (univ.filter (fun i => i ∉ s)).card = n-s.card by omega]

theorem prefix_bound {α : Type} [DecidableEq α] (a : Finset α)
    (s : Finset (Fin n)) (bits : α → Fin n → Bool)
    (hp : Set.InjOn bits a) (g : α → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ a, g z ≤ r ^ (s.filter (fun i => changeBits (bits z) i)).card) :
    ∑ z ∈ a, g z ≤ (1+r)^s.card * 2^(n-s.card) := by
  let f (x : Fin n → Bool) := r ^ (s.filter (fun i => x i)).card
  let u := fun z => changeBits (bits z)
  have hu : Set.InjOn u a := fun _ hx _ hy he => hp hx hy (changes_injective he)
  rw [← flag_sum]
  calc
    _ ≤ ∑ z ∈ a, f (u z) := sum_le_sum h
    _ = ∑ x ∈ a.image u, f x := (sum_image hu).symm
    _ ≤ ∑ x, f x := sum_le_univ_sum_of_nonneg fun x => pow_nonneg hr _

#print axioms changes_injective
#print axioms flag_sum
#print axioms prefix_bound
end DigitWindow
