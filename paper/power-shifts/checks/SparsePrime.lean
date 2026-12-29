import SparseWindow
import Mathlib.Data.Nat.Prime.Basic
namespace SparseTransfer
open Finset

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def radius (n J : ℕ) := 2*(n+J^2)
def primes (L : ℕ) := (range (L+1)).filter Nat.Prime
def rep (m : ℕ) := ((range (2*m+1)).filter fun p => Nat.Prime p ∧ Nat.Prime (2*m-p)).card
def embeds (e : ℕ →+ G) (n J : ℕ) :=
  ∀ x y, x ≤ 2*radius n J → y ≤ 2*radius n J → e x = e y → x=y

variable (e : ℕ →+ G) {n J : ℕ}
def twice : ℕ →+ G := e+e
def primesIn (n J : ℕ) := (primes (radius n J)).image e
def column (n J : ℕ) := (primes (radius n J)).image (fun p => e (2*n) - e p)

omit [Fintype G] [DecidableEq G] in
lemma twice_at (t : ℕ) : twice e t = e (2*t) := by simp [twice,two_mul]
omit [Fintype G] [DecidableEq G] in
lemma faithful_double (he : embeds e n J) : Faithful (twice e) J := by
  intro x y hx hy hh
  rw [twice_at,twice_at] at hh
  have := he _ _ (by unfold radius;omega) (by unfold radius;omega) hh
  omega

omit [Fintype G] in
lemma exact_pair (he : embeds e n J) {j p : ℕ} (hj : j ≤ J) (hp : p ∈ primes (radius n J)) :
    e (2*n) - e p + twice e (j^2) ∈ primesIn e n J ↔ Nat.Prime (2*(n+j^2)-p) := by
  have ht : 2*(n+j^2) ≤ radius n J := by
    have := Nat.pow_le_pow_left hj 2
    unfold radius
    omega
  have hl := mem_range.mp (mem_filter.mp hp).1
  have h : e (2*n)-e p+twice e (j^2) = e (2*(n+j^2)) - e p := by
    rw [twice_at,sub_add_eq_add_sub,←map_add,mul_add]
  rw [h,primesIn,mem_image]
  constructor
  · rintro ⟨q,hq,hh⟩
    have hq' := mem_range.mp (mem_filter.mp hq).1
    rw [eq_sub_iff_add_eq,←map_add] at hh
    have := he _ _ (by omega) (by omega) hh
    rw [show 2*(n+j^2)-p=q by omega]
    exact (mem_filter.mp hq).2
  intro hq
  have := hq.two_le
  exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩,by
    rw [eq_sub_iff_add_eq,←map_add,Nat.sub_add_cancel (by omega)]⟩

lemma prime_response (he : embeds e n J) {j : ℕ} (hj : j ≤ J) :
    response (ind (column e n J)) (ind (primesIn e n J)) (twice e (j^2)) =
    (rep (n+j^2) : ℝ) := by
  rw [response,ind_sum _ (fun x => ind (primesIn e n J) (x+twice e (j^2))),
    column,sum_image]
  · have heq : ((primes (radius n J)).filter fun p =>
        e (2*n)-e p+twice e (j^2) ∈ primesIn e n J) =
        ((range (2*(n+j^2)+1)).filter fun p => p.Prime ∧ (2*(n+j^2)-p).Prime) := by
      ext p
      rw [mem_filter,mem_filter,mem_range]
      have ht : 2*(n+j^2) ≤ radius n J := by
        have := Nat.pow_le_pow_left hj 2
        unfold radius
        omega
      constructor
      · rintro ⟨hp,hq⟩
        have hh := (exact_pair e he hj hp).mp hq
        have := hh.two_le
        exact ⟨by omega,(mem_filter.mp hp).2,hh⟩
      rintro ⟨hp,hp',hq⟩
      have hh : p ∈ primes (radius n J) := mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩
      exact ⟨hh,(exact_pair e he hj hh).mpr hq⟩
    unfold ind rep
    rw [←sum_filter,heq,sum_const,nsmul_eq_mul,mul_one]
  intro p hp q hq hh
  have hl := mem_range.mp (mem_filter.mp hp).1
  have hu := mem_range.mp (mem_filter.mp hq).1
  exact he _ _ (by omega) (by omega) (sub_right_inj.mp hh)

#print axioms faithful_double
#print axioms prime_response
end SparseTransfer
