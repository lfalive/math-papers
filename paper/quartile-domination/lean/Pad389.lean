import Fixed389
import LowCap389
open Finset SimpleGraph
namespace WoW389.Fixed

theorem shift (n d r h : ℕ) (hh : h ≤ r) (hd : d ≤ n) (hk : r+d ≤ n) :
    (n-d).choose r * (n+1) ≤ (n+1-d).choose r * (n+1-h) := by
  rw [show n+1-d=n-d+1 by omega]
  have h1 : (n-d).choose r ≤ (n-d+1).choose r := Nat.choose_le_choose _ (by omega)
  calc
    _ = (n-d).choose r * (n-d+1) + (n-d).choose r * d := by rw [← mul_add]; congr 1; omega
    _ ≤ _ := by
      rw [Nat.choose_mul_succ_eq]
      refine (Nat.add_le_add_left (Nat.mul_le_mul_right d h1) _).trans ?_
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)

theorem pad (n k m a g : ℕ) (hk : k+5 ≤ n)
    (hg : n.choose (k+1) * g ≤ bill n k m a) :
    (n+1).choose (k+1) * g ≤ bill (n+1) k m a := by
  have h1 := shift n 1 (k+1) (k+1) le_rfl (by omega) (by omega)
  have h2 := shift n 3 (k+2) (k+1) (by omega) (by omega) (by omega)
  have h3 := shift n 3 (k+1) (k+1) le_rfl (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-(k+1) by omega)
  have h4 := Nat.mul_le_mul_right (n+1) hg
  unfold bill rest at *
  have h5 := Nat.choose_mul_succ_eq n (k+1)
  have h6 := Nat.mul_le_mul_left a h1
  have h7 := Nat.mul_le_mul_left m (Nat.add_le_add (Nat.mul_le_mul_left 2 h2)
    (Nat.mul_le_mul_left 3 h3))
  linarith only [h4,h6,h7,congrArg (fun x : ℕ => x*g) h5,congrArg (fun x : ℕ => x*(k+1)) h5]

theorem padded {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) {N k : ℕ} (hk : k+5 ≤ Fintype.card V) (hN : Fintype.card V ≤ N) :
    N.choose (k+1) * (mult G * (quart G + (low G).card)) ≤
      bill N k (mult G) (low G).card := by
  induction hN with
  | refl => exact (Nat.mul_le_mul_left _ hf).trans (fixed G k hc hn)
  | @step n h ih => exact pad n k _ _ _ (hk.trans h) ih
end WoW389.Fixed
#print axioms WoW389.Fixed.padded
