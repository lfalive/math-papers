import SparseGate

namespace SparseTransfer
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable {e : ℕ →+ G} {n J k : ℕ} {m : G → ℝ} {D : ℝ}

theorem many_large (he : embeds e n J) (hk : J^2 ≤ 2^k) (hd : 0 ≤ D)
    (hb : smallError e m n J k D) (S : Finset ℕ) (hs : S ⊆ Icc 1 J) (hm : 3*J ≤ 4*S.card)
    (hg : ∀ j ∈ S, Nat.sqrt n + 2*D ≤ 2*estimate e m n J j) :
    J < 2*((Icc 1 J).filter fun j => Nat.sqrt n ≤ 2*rep (n+j^2)).card := by
  refine pass e m he hk hd hb S hs hm _ ?_
  intro j hj hh
  have ht : (2:ℝ)*rep (n+j^2) < Nat.sqrt n := by
    rw [← Nat.cast_ofNat,←Nat.cast_mul]
    exact Nat.cast_lt.mpr (lt_of_not_ge hh)
  refine le_trans ?_ (neg_le_abs _)
  linarith only [ht,hg j hj]

theorem many_small (he : embeds e n J) (hk : J^2 ≤ 2^k) (hd : 0 ≤ D)
    (hb : smallError e m n J k D) (S : Finset ℕ) (hs : S ⊆ Icc 1 J) (hm : 3*J ≤ 4*S.card)
    {c : ℕ} (hg : ∀ j ∈ S, estimate e m n J j + D ≤ (c:ℝ)*rep n) :
    J < 2*((Icc 1 J).filter fun j => rep (n+j^2) ≤ c*rep n).card := by
  refine pass e m he hk hd hb S hs hm _ ?_
  intro j hj hh
  have ht : (c:ℝ)*rep n < rep (n+j^2) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_lt.mpr (lt_of_not_ge hh)
  refine le_trans ?_ (le_abs_self _)
  linarith only [ht,hg j hj]

#print axioms many_large
#print axioms many_small
end SparseTransfer
