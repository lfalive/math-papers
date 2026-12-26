import CardPrice389
import LastFixed389
open Finset SimpleGraph
namespace WoW389.Fixed

theorem descent (n l d : ℕ) (h : d ≤ n) :
    (∑ i ∈ Ico d n, (n-1-i).choose (l+1)) = (n-d).choose (l+2) := by
  induction h using Nat.decreasingInduction with
  | self => simp
  | of_succ d h ih =>
    rw [sum_eq_sum_Ico_succ_bot h,ih,show n-(d+1)=n-1-d by omega,
        show n-d=n-1-d+1 by omega,Nat.choose_succ_succ' _ (l+1)]

def clipped (n l k m a : ℕ) :=
  n.choose (l+1)*((3*k-2)*(l+1)+2*n) +
  3*k*(a*(n-1).choose (l+1)) +
  m*((∑ d ∈ Ico 3 k, fee n l k d)+
    (k * rest n l k + (2*k-2)*(n-k).choose (l+2)))

theorem same {n k : ℕ} (l m a : ℕ) (hl : 3 ≤ k) (hk : k ≤ n) :
    full n l k m a = clipped n l k m a := by
  have e : ∀ d ∈ Ico k n, fee n l k d =
      k*fall n l d + (2*k-2)*(n-1-d).choose (l+1) := by
    intro d hd
    have h := (mem_Ico.mp hd).1
    rw [fee, min_eq_left h,fall,ite_eq_right (by omega : d ≠ 0),
        show 3*k-2* k=k by omega,show 3*k-2=k+(2*k-2) by omega]
    ring
  unfold full clipped
  rw [← sum_Ico_consecutive _ hl hk, sum_congr (s₁ := Ico k n) rfl e,
      sum_add_distrib,← mul_sum,← mul_sum,tail _ _ _ hl hk,descent _ _ _ hk]

theorem clip {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hf : fails G) {q m a : ℕ} (hq : quart G = q)
    (hm : mult G = m) (ha : (low G).card = a) (n l k : ℕ)
    (hl : 3 ≤ k) (hk : k ≤ n)
    (z : clipped n l k m a < n.choose (l+1) * (3*k*(m*(q+a)))) :
    Fintype.card V ≠ n := by
  intro e
  have g := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (3*k) hf)).trans
    (priced G l k (by omega))
  rw [hq,hm,ha,e,same l m a hl hk] at g
  exact z.not_ge g

end WoW389.Fixed
#print axioms WoW389.Fixed.clip
