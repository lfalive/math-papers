import XorOrbit
import Mathlib.Algebra.Ring.Parity

/-! Even orbits and the odd crossing condition. -/
namespace XorOrbit
open Finset
variable {A S T : Finset ℕ} {b r : ℕ}

def cross (S T : Finset ℕ) (d : ℕ) := S.filter fun x => x ^^^ d ∈ T
def Cut (A : Finset ℕ) (b : ℕ) :=
  A.Nonempty ∧ ∀ S : Finset ℕ, S ⊆ A → S.Nonempty → S ≠ A →
    ∃ d < 2^b, Odd ((S.filter (fun x => x ^^^ d ∈ A ∧ x ^^^ d ∉ S)).card)

theorem even_involution {α : Type*} [LinearOrder α] {U : Finset α}
    (f : α → α) (hf : ∀ x ∈ U, f x ∈ U) (hi : ∀ x ∈ U, f (f x) = x)
    (hn : ∀ x ∈ U, x ≠ f x) : Even U.card := by
  let P (x : α) := x < f x
  have e : (U.filter P).card = (U.filter fun x => ¬ P x).card := by
    apply card_bij' (fun x _ => f x) (fun x _ => f x)
    · intro x hx
      obtain ⟨hu,hx⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨hf _ hu,?_⟩
      unfold P
      rw [hi _ hu]
      exact not_lt.mpr (le_of_lt hx)
    · intro x hx
      obtain ⟨hu,hx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hf _ hu,?_⟩
      unfold P
      rw [hi _ hu]
      exact lt_of_le_of_ne (le_of_not_gt hx) (hn x hu).symm
    · exact fun x hx => hi x (mem_filter.mp hx).1
    · exact fun x hx => hi x (mem_filter.mp hx).1
  exact ⟨_, by rw [← card_filter_add_card_filter_not (s := U) P,e]⟩

theorem period_even (hp : Period A r) (hr : r ≠ 0) : Even A.card :=
  even_involution (fun x => x ^^^ r) hp (fun x _ => cancel x r) fun x _ h =>
    hr (by rw [← start x r,← h,Nat.xor_self])

theorem no_subperiod (hc : Cut A b) (hs : S ⊆ A) (hS : S.Nonempty)
    (hr : r ≠ 0) (hp : Period A r) (ht : Period S r) : S = A := by
  by_contra h
  obtain ⟨d,_,hd⟩ := hc.2 S hs hS h
  apply Nat.not_even_iff_odd.mpr hd
  apply period_even _ hr
  intro x hx
  obtain ⟨hx,ha,hn⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨ht _ hx,?_⟩
  rw [show x ^^^ r ^^^ d = x ^^^ d ^^^ r by ac_rfl]
  exact ⟨hp _ ha,fun hy => hn (by simpa only [cancel] using ht _ hy)⟩

theorem cut_free (hc : Cut A b) (h : 2 < A.card) : Free A := by
  intro r hr hp
  obtain ⟨x,hx⟩ := hc.1
  have sub : ({x,x ^^^ r} : Finset ℕ) ⊆ A := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact hx
    · exact hp _ hx
  have he : ({x,x ^^^ r} : Finset ℕ) = A :=
    no_subperiod hc sub (by simp) hr hp (by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> simp)
  exact Nat.not_lt.mpr (he ▸ card_le_two) h

#print axioms period_even
#print axioms no_subperiod
#print axioms cut_free

end XorOrbit
