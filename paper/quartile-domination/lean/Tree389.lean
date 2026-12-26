import Safe389

/-! The tree-component inequality for an arbitrary initial seed. -/
open Finset SimpleGraph
namespace WoW389.Tree
noncomputable section
open Pri Pri.Arith
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V)

def cost (v : V) := due (mark X v) (cnt G v X)

theorem cost_split (v : V) :
    cost G X v = (ind (v ∈ X) - ind (v ∈ rich G X))*I +
      ind (v ∈ weak G X) + ind (v ∈ links G X)*(I+D) +
        (if v ∈ rows G X then cost G X v else 0) := by
  by_cases hx : v ∈ X
  · by_cases hr : 2 ≤ cnt G v X
    · simp [rich,weak,links,rows,hx,hr,ind]
    · have he : cnt G v X = 0 ∨ cnt G v X = 1 := by omega
      rcases he with e|e <;>
        norm_num [rich,weak,links,rows,hx,e,ind,cost,mark,due,B,B1,digit,I,S]
  · by_cases hr : 3 ≤ cnt G v X
    · have h1 : ¬cnt G v X ≤ 1 := by omega
      have h2 : cnt G v X ≠ 2 := by omega
      simp [rich,weak,links,rows,hx,hr,h1,h2,ind]
    · have he : cnt G v X = 0 ∨ cnt G v X = 1 ∨ cnt G v X = 2 := by omega
      rcases he with e|e|e <;>
        norm_num [rich,weak,links,rows,hx,e,ind,cost,mark,due,B,B0,digit,I,D,S]

theorem total_cost :
    ∑ v, cost G X v = ((X.card:ℝ)-(rich G X).card)*I +
      (weak G X).card + (↑(links G X).card:ℝ)*(I+D) + ∑ v ∈ rows G X, cost G X v := by
  conv_lhs => enter [2,v]; rw [cost_split]
  simp only [sum_add_distrib,← sum_mul,sum_sub_distrib,ind_sum,← sum_filter]
  simp

theorem tree_bound :
    (gamma G:ℝ) ≤ (1-I)*X.card + ∑ v, due (mark X v) (cnt G v X) := by
  have : NeZero (160*T) := ⟨by decide⟩
  have h0 : ∀ v ∈ small G X, (request G X v).Enough ∅ := by
    intro v hv
    obtain ⟨_,h⟩ := profile G X hv
    exact Row.profile_enough h
  obtain ⟨W,hw,h,h1⟩ := schedule (request G X) (small G X) guarantee
    (fun _ => size_ok G X) h0 (A := active G X) (fun _ => height G X)
  have h2 := bound G (dominates_final G X hw h)
  have h3 : (gamma G:ℝ)+W.card ≤ X.card+(weak G X).card := by
    exact_mod_cast (Nat.add_le_add_right h2 W.card).trans (final_card G X hw)
  have h4 := sum_le_sum (s := small G X) fun _ hv => requested_fee G X hv
  have h5 : ∑ v ∈ small G X, due (mark X v) (cnt G v X) ≤ ∑ v ∈ rows G X, cost G X v :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => due_nn _ _)
  have h6 := target_sum G X
  change (gamma G:ℝ) ≤ (1-I)*X.card + ∑ v, cost G X v
  rw [total_cost]
  linarith only [h1,h3,h4,h5,h6]

#print axioms tree_bound
end
end WoW389.Tree
