import PressureNum389
import Press389
import Degrees389

/-! The unforced prices for all degrees, truncated at 58. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def basePrice := up a 58 P
def budget (d : ℕ) :=
  if 3 ≤ d ∧ d < 58 then up a d P - (if d ≤ 17 then credit d else 0)
  else basePrice

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem budget_check :
    allBelow (fun j => decide (basePrice ≤ budget (j+3))) 55 = true ∧
      acc (fun j => budget (j+3)) 55 + basePrice = 15975954 := by decide +kernel

theorem budget_small {d : ℕ} (hd : d ∈ Ico 3 (55+3)) :
    (basePrice:ℝ) ≤ budget d := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hd
  have he := all_ok budget_check.1 (d-3) (by omega)
  rw [Nat.sub_add_cancel h1] at he
  exact Nat.cast_le.mpr (of_decide_eq_true he)

theorem budget_high {d : ℕ} (hd : 58 ≤ d) : budget d = basePrice := by
  simp [budget,hd.not_gt]

theorem budget_total :
    ∑ d ∈ Ico 3 (55+3), (budget d:ℝ) + (basePrice:ℝ) = 15975954 := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel,← Nat.cast_sum]
  simp_rw [Nat.add_comm 3,← acc_eq]
  exact_mod_cast budget_check.2

theorem budget_le {d : ℕ} (hd : 3 ≤ d) : (P:ℝ)*unforced d ≤ budget d := by
  have ha : a ≤ P := by decide
  by_cases h : d < 58
  · simp only [unforced,hd,true_and,p_cast,budget,h,↓reduceIte,mul_sub]
    apply le_trans (sub_le_sub (up_ok ha d P) le_rfl)
    split
    · simp only [tax,mul_div_cancel₀ _ Ppos.ne']
      rcases le_total (credit d) (up a d P) with e|e
      · rw [Nat.cast_sub e]
      · rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero]
        exact sub_nonpos.mpr (Nat.cast_le.mpr e)
    · simp
  · have ht : ¬ d ≤ 17 := by omega
    simp only [unforced,ht,and_false,↓reduceIte,sub_zero,budget_high (le_of_not_gt h),p_cast]
    exact le_trans (mul_le_mul_of_nonneg_left
      (value_mono (prob_ok ha) (le_of_not_gt h)) Ppos.le) (up_ok ha _ _)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem unforced_total (hn : Fintype.card V ≤ 56 * mult G) (hm : ∀ v, 3 ≤ G.degree v) :
    (P:ℝ) * ∑ v, unforced (G.degree v) ≤ 15975954 * mult G := by
  have hz : low G = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    have h1 := (mem_filter.mp hv).2
    have h2 := hm v
    omega
  let c := fun d => (budget d:ℝ)
  have hh : ∀ d, 55+3 ≤ d → c d ≤ basePrice := fun d hd => by
    rw [show c d = (budget d:ℝ) from rfl,budget_high hd]
  have hl : ∀ d ≤ 2, c d ≤ basePrice := fun d hd => by
    simp [c,budget,show ¬3 ≤ d by omega]
  have h := degree_sum G c 55 basePrice basePrice hh (fun _ hd => budget_small hd) hl
  unfold c at h
  have ht := eq_sub_of_add_eq budget_total
  rw [sum_sub_distrib,ht,hz,card_empty,Nat.cast_zero,sum_const,
    Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [mul_sum]
  refine (sum_le_sum fun v _ => budget_le (hm v)).trans (h.trans ?_)
  have h1 : (Fintype.card V:ℝ) ≤ 56 * mult G := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) basePrice)]

#print axioms unforced_total
end
end WoW389.Lottery
