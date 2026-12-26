import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Sample389
open Finset SimpleGraph
namespace WoW389.Fixed

def rest (n k d : ℕ) :=
  2 * Nat.choose (n-d) (k+2) + d * Nat.choose (n-d) (k+1)

theorem tail (n k d : ℕ) (hd : 3 ≤ d) (h : d ≤ n) :
    (∑ i ∈ Ico d n, fall n k i) = rest n k d := by
  induction h using Nat.decreasingInduction with
  | self => simp [rest]
  | of_succ d h ih =>
    rw [sum_eq_sum_Ico_succ_bot h,ih (by omega)]
    unfold rest fall
    rw [ite_eq_right (by omega : d ≠ 0),
        show n-(d+1) = n-1-d by omega, show n-d=n-1-d+1 by omega,
        Nat.choose_succ_succ' _ (k+1),Nat.choose_succ_succ' _ k]
    ring

def bill (n k m a : ℕ) :=
  n.choose (k+1) * (k+1) + a * (n-1).choose (k+1) + m * rest n k 3

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem fixed (k : ℕ) (hc : G.Connected) (hn : 2 < Fintype.card V) :
    (Fintype.card V).choose (k+1) * gamma G ≤
      bill (Fintype.card V) k (mult G) (low G).card := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let S := powersetCard (k+1) (univ : Finset V)
  let f (v : V) := (S.filter fun s => badAt G s v).card
  have hS : S.card = (Fintype.card V).choose (k+1) := by simp [S]
  have h1 : S.card * gamma G ≤ S.card*(k+1) + ∑ v, f v := by
    have he := sum_le_sum (s := S) (f := fun _ => gamma G)
      (g := fun s => k+1+(univ.filter (badAt G s)).card)
      (fun s hs => by simpa only [(mem_powersetCard.mp hs).2] using add_bad G s)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,card_filter] at he
    rw [sum_comm (s := S)] at he
    simpa only [f,card_filter,mul_add] using he
  rw [hS,← sum_add_sum_compl (low G) f,← add_assoc] at h1
  unfold bill
  refine le_trans h1 (Nat.add_le_add (Nat.add_le_add_left ?_ _) ?_)
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    have h : (S.filter fun s => badAt G s v) ⊆ powersetCard (k+1) (univ.erase v) := by
      intro s hs
      obtain ⟨h,ha,_⟩ := mem_filter.mp hs
      exact mem_powersetCard.mpr ⟨fun w hw => mem_erase.mpr
        ⟨fun e => ha (e ▸ hw),mem_univ _⟩,(mem_powersetCard.mp h).2⟩
    simpa only [card_powersetCard,card_erase_of_mem (mem_univ v),card_univ] using card_le_card h
  · let A := (low G)ᶜ
    have hr : ∀ v ∈ A, G.degree v ∈ Ico 3 (Fintype.card V) := by
      intro v hv
      have e : ¬ G.degree v ≤ 2 := by simpa [A, low] using hv
      exact mem_Ico.mpr ⟨by omega,degree_lt_card_verts _⟩
    have h2 : (∑ v ∈ A, f v) ≤ ∑ v ∈ A, fall (Fintype.card V) k (G.degree v) :=
      sum_le_sum fun v _ => bad_count G v k (hc.preconnected.degree_pos_of_nontrivial v)
    refine h2.trans ?_
    rw [← sum_fiberwise_of_maps_to' hr (fall (Fintype.card V) k),← tail _ _ _ le_rfl hn,mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card
      (filter_subset_filter _ (subset_univ A))).trans (freq_le G d))

end WoW389.Fixed
#print axioms WoW389.Fixed.fixed
