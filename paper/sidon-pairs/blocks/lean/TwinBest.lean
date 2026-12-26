import TwinBudget
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

lemma right_diff (h c : ℕ) :
    cutFee (h+1) c + 2*(6*c^2+7*c+4) =
    cutFee h (c+1) + 2*h*(12*c+11) := by
  have h1 := saving (h+1) c
  have h2 := saving h (c+1)
  rw [show c+1+h=c+(h+1) by omega] at h2
  linarith only [h1,h2]

lemma go_right (h c : ℕ) (he : 2*h ≤ c) : cutFee (h+1) c < cutFee h (c+1) := by
  have hh := Nat.mul_le_mul_right c he
  nlinarith [right_diff h c]

lemma go_left (h c : ℕ) (he : c < 2*h) : cutFee h (c+1) < cutFee (h+1) c := by
  have hh := Nat.mul_le_mul_right c (show c+1 ≤ 2*h from he)
  nlinarith [right_diff h c]

lemma move_up (h c d : ℕ) (he : 2*(h+d) ≤ c+2) : cutFee (h+d) c ≤ cutFee h (c+d) := by
  induction d generalizing h with
  | zero => simp
  | succ d ih =>
    rw [show h+(d+1)=h+1+d by omega,show c+(d+1)=c+d+1 by omega]
    exact (ih _ (by omega)).trans (go_right h (c+d) (by omega)).le

lemma move_down (h c d : ℕ) (he : c+d ≤ 2*h) : cutFee h (c+d) ≤ cutFee (h+d) c := by
  induction d generalizing c with
  | zero => simp
  | succ d ih =>
    rw [show c+(d+1)=c+1+d by omega,show h+(d+1)=h+d+1 by omega]
    exact (ih _ (by omega)).trans (go_left (h+d) c (by omega)).le

def threshold (m : ℕ) := cutFee ((m+2)/3) (2*m/3)

theorem best (h c : ℕ) : threshold (c+h) ≤ cutFee h c := by
  let m := c+h
  let a := (m+2)/3
  let b := 2*m/3
  change cutFee a b ≤ _
  have hs : a+b=c+h := by unfold a b m; omega
  have h1 : 2*a ≤ b+2 := by unfold a b; omega
  have h2 : b ≤ 2*a := by unfold a b; omega
  by_cases he : h ≤ a
  · have h3 := move_up h b (a-h) (by omega)
    rwa [show h+(a-h)=a by omega,show b+(a-h)=c by omega] at h3
  have h3 := move_down a c (h-a) (by omega)
  rwa [show a+(h-a)=h by omega,show c+(h-a)=b by omega] at h3

theorem sufficient {L : ℕ → Finset ℕ} {S : Finset ℕ} (hl : Sound L S)
    (hs : ∀ i ∈ S, threshold (S.card-1) < (L i).card) :
    Feasible L S S := by
  by_cases he : S=∅
  · subst S
    exact empty _ _
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  exact uniform (h:=((S.card-1)+2)/3) (c:=2*(S.card-1)/3) hl (by omega) hs

theorem values : threshold 18=36650 ∧ cutFee 0 18=48134 ∧ threshold 15=21272 ∧
    threshold 21=58088 ∧ threshold 22=66782 := by decide

#print axioms best
#print axioms sufficient
#print axioms values
end
end JointGrid.Whole
