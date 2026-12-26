import AnchorNum389

/-! Local target and sign bounds independent of the graph. -/
open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

theorem height_bounds (z : ℕ) : 1 ≤ height z ∧ height z ≤ 2 := by
  unfold height; split <;> decide

theorem tag_small {k : ℕ} (hk : 2 ≤ k) : 1 ≤ tag k ∧ tag k ≤ 3 := by
  unfold tag; omega

theorem high_tag {h : ℕ} (hh : 4 ≤ h) : tag h = 3 := by unfold tag; omega
theorem low_tau {k : ℕ} (hk : k ≤ 1) : tau k = 0 := by simp [tau,hk]

theorem tau_bounds {k : ℕ} (hk : 2 ≤ k) :
    anchor ≤ tau k ∧ rebate k ≤ goal (tag k) ∧
    goal (tag k) ≤ anchor+tau k+rebate k ∧ goal (tag k) ≤ S := by
  have he : k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
  rcases he with rfl|rfl|hh
  · decide
  · decide
  · rw [high_tag hh]
    simp only [tau,rebate,show ¬k ≤ 1 by omega,show k ≠ 2 by omega,
      show k ≠ 3 by omega,↓reduceIte]
    decide

theorem earn_le {k : ℕ} (hk : 2 ≤ k) : earn k 1 ≤ anchor + tau k := by
  have := tau_bounds hk
  simp only [earn,discount,↓reduceIte]
  omega

theorem expense_eq {k : ℕ} (hk : 2 ≤ k) :
    expense 1 k + goal (tag k) = S + b 1 k := by
  simp only [expense,show k≠0 by omega,show k≠1 by omega,b,↓reduceIte,Nat.one_ne_zero]
  exact Nat.sub_add_cancel ((tau_bounds hk).2.2.2.trans (Nat.le_add_right _ _))

theorem only_low {i k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ 1) : chi i k h = -(neg i k:ℤ) := by
  simp [chi,hh,show k≠1 by omega]

theorem high_inc {i k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) : chi i k h = inc i k h := by
  simp [chi,show ¬h≤1 by omega,show k≠1 by omega]

theorem slot_le {i k h z s l : ℕ} (hh : 2 ≤ h) (hz : z = 0 ∨ z = tag h) :
    debit z s l ≤ slot i k s l + inc i k h := by
  unfold slot
  rcases hz with rfl|rfl
  · omega
  rcases (show h=2 ∨ h=3 ∨ 4≤h by omega) with rfl|rfl|h4
  · rw [show tag 2 = 1 by decide]
    omega
  · rw [show tag 3 = 2 by decide]
    omega
  · rw [high_tag h4]
    omega

theorem saturated {i k h : ℕ} (hk : 8 ≤ k) : chi i k h = 0 := by
  have he : min k 8 = 8 := min_eq_right hk
  simp only [chi,show k≠1 by omega,and_false,↓reduceIte,neg,inc,c00,c10,c02,c12,c03,c13,he]
  split_ifs <;> decide +kernel

theorem b_cap (i k : ℕ) : b i (min k 8) = b i k := by
  simp [b,b0,b1]

theorem clip_chi {i k h : ℕ} : chi i (min k 8) h = chi i k h := by
  rcases le_total k 8 with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,saturated (le_refl _),saturated h]

#print axioms tau_bounds
#print axioms saturated
end
end WoW389.Anchor
