import Avail389
import Slots389

/-! Combining pressure bounds with a fractional plan on admissible edges. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section

def aim (d h : ℕ) := min (2*P) (h*wt d)
theorem aim_le (d h : ℕ) : aim d h ≤ 2*P := min_le_left _ _
theorem aim_mono (d : ℕ) {h k : ℕ} (hk : h ≤ k) : aim d h ≤ aim d k :=
  min_le_min le_rfl (Nat.mul_le_mul_right _ hk)

def portion (d h : ℕ) := prob (aim d h) / h

theorem portion_bound (d h : ℕ) : portion d h ≤ prob (wt d) := by
  rcases Nat.eq_zero_or_pos h with h|h
  · subst h; rw [portion,Nat.cast_zero,div_zero,prob]; positivity
  · rw [portion,div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < ↑_),prob,prob,
      div_mul_eq_mul_div,div_le_div_iff_of_pos_right Ppos,mul_comm]
    exact_mod_cast (min_le_right (2*P) (_*wt d))

theorem aim_eq (d h : ℕ) : (h:ℝ)*portion d h = prob (aim d h) := by
  rcases Nat.eq_zero_or_pos h with h|h
  · subst h; simp [prob,aim]
  · exact mul_div_cancel₀ _ (by exact_mod_cast h.ne' : (↑_:ℝ) ≠ 0)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V}

def target (F : Finset V) (x : V) := aim (G.degree x) (avail G F x).card
def plan (F : Finset V) (x y : V) :=
  if allowed G F x y then portion (G.degree x) (avail G F x).card else 0

theorem plan_nn (F : Finset V) (x y : V) : 0 ≤ plan G F x y := by
  rw [plan]
  split
  · unfold portion prob; positivity
  · exact le_rfl

theorem plan_off {x y : V} (h : ¬allowed G F x y) : plan G F x y = 0 := by simp [plan,h]

theorem plan_le (F : Finset V) (x y : V) : plan G F x y ≤ prob (wt (G.degree x)) := by
  rw [plan]
  split
  · exact portion_bound _ _
  · unfold prob; positivity

theorem row_plan (F : Finset V) (x : V) : row (plan G F) x = prob (target G F x) := by
  simp only [row,plan,← sum_filter,sum_const,nsmul_eq_mul]
  exact aim_eq _ _

theorem bound_plan (F : Finset V) (x : V) : row (plan G F) x ≤ 2 := by
  rw [row_plan,target,prob,div_le_iff₀ Ppos]
  exact_mod_cast aim_le _ _

theorem total_plan (F : Finset V) (A : Finset V) (y : V) :
    ∑ x ∈ A, plan G F x y ≤ prob (∑ x ∈ A, wt (G.degree x)) := by
  apply (sum_le_sum fun x _ => plan_le G F x y).trans
  simp only [prob,Nat.cast_sum,div_eq_mul_inv,sum_mul,le_refl]

theorem col_plan (ht : tight G F) (y : V) : col (plan G F) y ≤ 2 := by
  by_cases hy : y ∈ F ∨ live G F y
  · have hn : ∀ x, plan G F x y = 0 := fun x => plan_off G
      (fun h => hy.elim h.2.2.1 h.2.2.2.1)
    simp [col,hn]
  push Not at hy
  have ha : ∀ x ∈ univ, x ∉ near G F y → plan G F x y = 0 := by
    intro x _ hx
    exact plan_off G (fun h => hx ((mem_near G).mpr ⟨h.1.symm,h.2.1⟩))
  rw [col,← sum_subset (subset_univ _) ha]
  apply (total_plan G F _ y).trans
  rw [prob,div_le_iff₀ Ppos]
  have hr := ht y hy.1
  simp only [room,hy.2,↓reduceIte] at hr
  exact_mod_cast hr

theorem fractional (ht : tight G F) : Fractional (plan G F) := by
  refine ⟨fun x y => ⟨plan_nn G F x y,?_⟩,bound_plan G F,col_plan G ht⟩
  by_cases h : allowed G F x y
  · exact (plan_le G F x y).trans (prob_ok (test_ok h.2.1.2).1.2.2.2.1).2
  · rw [plan_off G h]; exact zero_le_one

#print axioms fractional
end
end WoW389.Lottery
