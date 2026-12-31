import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Five independent pairs per round, using every pair once. -/
namespace PairTails.Match

open Finset

abbrev Club := Fin 10
abbrev Round := Fin 9
abbrev Game := Fin 5
abbrev Edge := Club × Club

def order (x y : Club) : Edge := (min x y,max x y)

def edge (t : Round × Game) : Edge :=
  if t.2.val = 0 then (⟨t.1.val, by omega⟩,9) else
    order ⟨(t.1.val+t.2.val)%9,by omega⟩ ⟨(t.1.val+9-t.2.val)%9,by omega⟩

def slot (a : Round) (s : Game × Bool) : Club :=
  if s.2 then (edge (a,s.1)).2 else (edge (a,s.1)).1

def pairs : Finset Edge := univ.filter (fun t ↦ t.1 < t.2)

set_option maxHeartbeats 1000000 in
theorem disjoint : ∀ (a : Round) (s t : Game × Bool), slot a s = slot a t → s=t := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem complete : univ.image edge = pairs := by
  decide +kernel

theorem unique : Function.Injective edge := by
  have h : (univ.image edge).card = (univ : Finset (Round × Game)).card := by
    rw [complete]
    decide +kernel
  exact fun _ _ he ↦ (card_image_iff.mp h) (mem_univ _) (mem_univ _) he

theorem left_lt (a : Round) (b : Game) : (edge (a,b)).1 < (edge (a,b)).2 := by
  have h : edge (a,b) ∈ pairs := complete ▸ mem_image_of_mem edge (mem_univ _)
  exact (mem_filter.mp h).2

theorem rounds (F : Edge → ℝ) :
    ∑ a : Round, ∑ b : Game, F (edge (a,b)) = ∑ t ∈ pairs, F t := by
  rw [← complete,sum_image unique.injOn,Fintype.sum_prod_type]

theorem union_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i ∈ S, f i ≤ ∑ i ∈ S, (1-f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi ↦ hf i (mem_insert_of_mem hi)
    have ht : (∏ i ∈ s, f i) ≤ 1 := by
      exact prod_le_one₀ (s:=s) (fun i hi ↦ (h i hi).1) (fun i hi ↦ (h i hi).2)
    rw [prod_insert ha,sum_insert ha]
    linarith only [ih h,mul_nonneg (sub_nonneg.mpr (hf a (mem_insert_self a s)).2)
      (sub_nonneg.mpr ht)]

theorem cover (F : Edge → ℝ) (hf : ∀ t ∈ pairs, 0 ≤ F t ∧ F t ≤ 1)
    (h : 301/8 ≤ ∑ t ∈ pairs, F t) :
    13/8 ≤ ∑ a : Round, ∏ b : Game, F (edge (a,b)) := by
  have hh : (∑ a : Round, (1-∏ b : Game, F (edge (a,b)))) ≤
      ∑ a : Round, ∑ b : Game, (1-F (edge (a,b))) := by
    exact sum_le_sum fun a _ ↦ union_bound univ (fun b ↦ F (edge (a,b)))
      (fun b _ ↦ hf _ (mem_filter.mpr ⟨mem_univ _,left_lt a b⟩))
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,rounds,Nat.cast_ofNat] at hh
  linarith only [hh,h]

#print axioms disjoint
#print axioms complete
#print axioms unique
#print axioms rounds
#print axioms union_bound
#print axioms cover

end PairTails.Match
