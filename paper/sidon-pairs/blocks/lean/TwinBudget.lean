import TwinRank
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def cutFee (h c : ℕ) := fee h c (h+1)

lemma first_eq (c n : ℕ) :
    fee 0 c n = 8*c^3+4*c^2+6*c+2*n*(2*c+1) := by
  simp [fee,initial,expense,more]
  ring

lemma first_step (c n : ℕ) : fee 0 c (n+1) ≤ fee 0 (c+1) n := by
  rw [first_eq,first_eq]
  nlinarith [Nat.zero_le (c*n),Nat.zero_le (c*c)]

lemma first_mono (c t n : ℕ) : fee 0 t (c+n-t) ≤ fee 0 c n ∨ c<t := by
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

lemma first_cap (c h : ℕ) : fee 0 c (h+1) ≤ cutFee h c := by
  simp [cutFee,fee,more]

theorem uniform {L : ℕ → Finset ℕ} {S : Finset ℕ} {c h : ℕ}
    (hl : Sound L S) (hs : S.card=c+h+1)
    (hb : ∀ i ∈ S, cutFee h c < (L i).card) : Feasible L S S := by
  have good (T : Finset ℕ) (ht : T ⊆ S) (hc : T.card ≤ c) : Feasible L S T := by
    induction T using Finset.induction with
    | empty => exact empty _ _
    | @insert a T ha ih =>
      obtain ⟨hi,ht⟩ := insert_subset_iff.mp ht
      rw [card_insert_of_notMem ha] at hc
      have hk := (first_mono c T.card (h+1)).resolve_right (by omega)
      apply extend_one hl (ih ht (by omega)) hi ha
      rw [card_sdiff_of_subset ht,hs,add_assoc]
      exact lt_of_le_of_lt (hk.trans (first_cap _ _)) (hb a hi)
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq (show c ≤ S.card by omega)
  have hp : ∀ i ∈ S \ T, fee ((S \ T).card-1) T.card (S \ T).card < (L i).card := by
    intro i hi
    rw [card_sdiff_of_subset ht,hT,hs,show c+h+1-c=h+1 by omega,Nat.add_sub_cancel]
    exact hb i (mem_sdiff.mp hi).1
  have hh := extend_count hl (good T ht hT.le) sdiff_subset disjoint_sdiff_self_left.symm hp
  rwa [union_sdiff_of_subset ht] at hh

lemma choose_two (h : ℕ) : 2*h.choose 2+h=h^2 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

lemma choose_three (h : ℕ) : 6*h.choose 3+3*h^2=h^3+2*h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.choose_succ_succ]
    linarith [choose_two h]

theorem saving (h c : ℕ) :
    cutFee h c + 2*h*(6*c^2+7*c+h+3) = cutFee 0 (c+h) := by
  have ht := congrArg (fun n : ℕ => n*c) (choose_two h)
  unfold cutFee
  rw [first_eq]
  unfold fee initial expense more cost
  linarith only [choose_three h,choose_two h,ht]

#print axioms uniform
#print axioms saving
end
end JointGrid.Whole
