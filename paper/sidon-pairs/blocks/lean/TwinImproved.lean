import TwinFewer
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

variable {B T S U : Finset ℕ} {L : ℕ → Finset ℕ}

theorem reduced_ranked (hl : Sound L S) :
    Feasible L S S ↔ ∀ U ⊆ S, U.Nonempty → fewerRanks L S U → Feasible L S U := by
  constructor
  · exact fun ⟨f,h⟩ _ hs _ _ => ⟨f,h.reduce hl hs⟩
  intro h
  by_contra hn
  obtain ⟨U,hU⟩ := exists_bad hn
  exact hU.2.2.1 (h U hU.1 hU.2.1 (hU.fewer hl))

namespace Improved

def cut (h c : ℕ) := smaller h c (h+1)

lemma initial_bound (h c : ℕ) : 4*h + fee 0 c (h+1) ≤ cutFee h c := by
  unfold cutFee fee
  simp only [more,Nat.zero_mul,Nat.choose_zero_succ]
  nlinarith [Nat.zero_le (h * cost (2*c)),Nat.zero_le (h * c),
    Nat.zero_le (h*h)]

lemma bridge (h c : ℕ) : cut h c + credit h c = cutFee h c := by
  have h0 := first_eq c (h+1)
  have hm := initial_bound h c
  unfold cut smaller cutFee
  apply Nat.sub_add_cancel
  unfold cutFee at hm
  unfold credit
  nlinarith

lemma first_step (c n : ℕ) : smaller 0 c (n+1) ≤ smaller 0 (c+1) n := by
  have he : fee 0 c (n+1)+6 ≤ fee 0 (c+1) n := by
    rw [first_eq,first_eq]
    nlinarith [Nat.zero_le (c*n),Nat.zero_le (c*c)]
  unfold smaller credit
  omega

lemma first_mono (c t n : ℕ) : smaller 0 t (c+n-t) ≤ smaller 0 c n ∨ c<t := by
  by_cases h : c<t
  · exact Or.inr h
  left
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [hd,show t+d+n-t=d+n by omega]
  clear hd h
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [show d+1+n=d+n+1 by omega,show t+(d+1)=t+1+d by omega]
    exact (first_step _ _).trans (ih _)

lemma first_cap (c h : ℕ) : smaller 0 c (h+1) ≤ cut h c := by
  have hm := initial_bound h c
  have he : 4*h + fee 0 c (h+1) ≤ cut h c + credit h c := hm.trans_eq (bridge h c).symm
  unfold smaller credit
  unfold credit at he
  omega

theorem step (hl : Sound L S) (ht : Feasible L S T) {i : ℕ} (hi : i ∈ S) (hn : i ∉ T)
    (hp : smaller 0 T.card (S \ T).card < (L i).card) : Feasible L S (insert i T) := by
  have h := better hl ht (singleton_subset_iff.mpr hi) (disjoint_singleton_right.mpr hn)
    (by simpa using hp)
  simpa using h

theorem simultaneous {c h : ℕ}
    (hl : Sound L S) (hs : S.card=c+h+1)
    (hb : ∀ i ∈ S, cut h c < (L i).card) : Feasible L S S := by
  have good (T : Finset ℕ) (ht : T ⊆ S) (hc : T.card ≤ c) : Feasible L S T := by
    induction T using Finset.induction with
    | empty => exact empty _ _
    | @insert a T ha ih =>
      obtain ⟨hi,ht⟩ := insert_subset_iff.mp ht
      rw [card_insert_of_notMem ha] at hc
      have hk := (first_mono c T.card (h+1)).resolve_right (by omega)
      apply step hl (ih ht (by omega)) hi ha
      rw [card_sdiff_of_subset ht,hs,add_assoc]
      exact lt_of_le_of_lt (hk.trans (first_cap _ _)) (hb a hi)
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq (show c ≤ S.card by omega)
  have hp : ∀ i ∈ S \ T, smaller ((S \ T).card-1) T.card (S \ T).card < (L i).card := by
    intro i hi
    rw [card_sdiff_of_subset ht,hT,hs,show c+h+1-c=h+1 by omega,Nat.add_sub_cancel]
    exact hb i (mem_sdiff.mp hi).1
  have hh := better hl (good T ht hT.le) sdiff_subset disjoint_sdiff_self_left.symm hp
  rwa [union_sdiff_of_subset ht] at hh

#print axioms reduced_ranked
#print axioms bridge
#print axioms simultaneous
end Improved
end
end JointGrid.Whole
