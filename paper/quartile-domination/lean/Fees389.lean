import Penalty389
import Weights389

/-! A packed row certificate tests one logarithm and three weighted sums. -/
open Finset
namespace WoW389.Pri.Arith
noncomputable section

abbrev Rates := ℕ → ℕ → ℕ → ℕ

def checked (f : Rates) (b s z : ℕ) : Bool :=
  s+2*b == 0 || (allBelow (fun j => test (s+2*b) b j (digit 16 z j)) 160 &&
    allBelow (fun i => decide (sumFee (w (i+1)) z ≤ f (i+1) b s)) 3)

def price (f : Rates) (h s l : ℕ) :=
  if 0 < s ∨ 2 ≤ l then f h (l-1) s else M * (3677426857-(h-1)*1368993693)

theorem from_checked {f : Rates} {h s l z : ℕ} (hh : 1 ≤ h ∧ h ≤ 3)
    (hc : checked f (l-1) s z = true) :
    ((S:ℝ)*M) * J h s l ≤ (price f h s l:ℝ) := by
  by_cases hsl : 0 < s ∨ 2 ≤ l
  · simp only [checked,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at hc
    obtain ⟨hz,hf⟩ := hc.resolve_left (by omega)
    have he := all_ok hf (h-1) (by omega)
    rw [Nat.sub_add_cancel hh.1,decide_eq_true_eq] at he
    rw [price,ite_eq_left hsl,J,bill,ite_eq_left hsl]
    exact (fee_checked (W := w h) rfl rfl hz h Q (fun _ => rfl)).trans
      (Nat.cast_le.mpr he)
  · rw [price,ite_eq_right hsl,J,bill,ite_eq_right hsl]
    obtain rfl|rfl|rfl : h = 1 ∨ h = 2 ∨ h = 3 := by omega
    all_goals norm_num [target,I,D,M,T,U,S]

#print axioms from_checked
end
end WoW389.Pri.Arith
