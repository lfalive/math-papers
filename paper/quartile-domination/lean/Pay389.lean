import NodePay389
import AnchorSeed389

/-! Symmetric summation of the two endpoint charges. -/
open Finset SimpleGraph
namespace WoW389.Anchor.Mates
noncomputable section
open Lottery WoW389.Tree Pri.Arith
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (M : Mates G) (x y : V)

omit [Fintype V] in
theorem high_fee (X : Finset V) :
    incident G X x y ≤ extraPay G X x y := by
  have h1 := (slot_leaks (marked X x) (nonmate G X x) (nonmate G X y)).1
  have h2 := (slot_leaks (marked X y) (nonmate G X y) (nonmate G X x)).2
  unfold incident directional extraPay
  have ha := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg (mark X y))
  have hb := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg (mark X x))
  exact_mod_cast add_le_add ha hb

omit [Fintype V] in
theorem incident_rev (X : Finset V) : incident G X x y = incident G X y x := add_comm _ _

theorem positive (X : Finset V) : 0 ≤ M.portion x y X := by
  unfold portion
  split <;> positivity

theorem price_edge (hd : ∀ v, 3 ≤ G.degree v) (he : G.Adj x y) :
    M.draw.av (fun X => incident G X x y) ≤
      M.draw.av (fun X => M.portion x y X) + M.draw.av (fun X => M.portion y x X) := by
  by_cases hx : G.degree x ≤ 11
  · by_cases hy : G.degree y ≤ 11
    · simp only [portion,hx,hy,↓reduceIte,minorPay,M.draw.const]
      rcases le_total (G.degree x) (G.degree y) with h|h
      · exact M.minor x y he (hd _) h hy
      · rw [show (fun X => incident G X x y) = (fun X => incident G X y x) from funext (incident_rev x y)]
        rw [add_comm]
        exact M.minor y x he.symm (hd _) h hx
    · rw [← M.draw.add]
      refine M.draw.le fun X _ => le_trans ?_ (le_add_of_nonneg_left (M.positive x y X))
      rw [incident_rev x y X,portion,ite_eq_right hy]
      exact high_fee y x X
  · rw [← M.draw.add]
    refine M.draw.le fun X _ => le_trans ?_ (le_add_of_nonneg_right (M.positive y x X))
    rw [portion,ite_eq_right hx]
    exact high_fee x y X

omit [DecidableEq V] in
theorem reverse_sum (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, f x y = ∑ x, ∑ y ∈ G.neighborFinset x, f y x := by
  have he : ∀ x, G.neighborFinset x = univ.filter (G.Adj x) := by intro x; ext; simp
  simp_rw [he,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  refine sum_congr rfl ?_
  intro x _
  simp [adj_comm]

theorem all_edges (hd : ∀ v, 3 ≤ G.degree v) :
    ∑ x, ∑ y ∈ G.neighborFinset x, M.draw.av (fun X => (directional G X x y:ℝ)) ≤
      ∑ x, ∑ y ∈ G.neighborFinset x, M.draw.av (fun X => M.portion x y X) := by
  have h := sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := G.neighborFinset x) fun y h =>
      M.price_edge x y hd ((G.mem_neighborFinset _ _).mp h))
  simp only [incident,M.draw.add,sum_add_distrib] at h
  rw [← reverse_sum G (fun x y => M.draw.av (fun X => (directional G X x y:ℝ))),
      ← reverse_sum G (fun x y => M.draw.av (fun X => M.portion x y X))] at h
  linarith only [h]

theorem own_pos (X : Finset V) :
    (seedValue G X x:ℝ) = expense (mark X x) (nonmate G X x) +
      ∑ y ∈ G.neighborFinset x, (directional G X x y:ℝ) := by
  rw [seedValue,Int.cast_add,Int.cast_natCast,Int.cast_sum]
  have he : ends G X x = (G.neighborFinset x).filter (· ∈ X) := by
    ext u
    simp [ends,and_comm]
  rw [he,sum_filter]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases hy : y ∈ X
  · simp [contact,directional,hy,nonmate_in G X y hy,show mark X y = 1 by simp [mark,hy]]
  simp [directional,mark,hy]

theorem seed_expect (hd : ∀ v, 3 ≤ G.degree v) :
    (S:ℝ) * gamma G ≤ ∑ x, M.draw.av (M.ticket x) := by
  have h1 : M.draw.av (fun _ => (S:ℝ) * gamma G) ≤
      M.draw.av (fun X => ∑ x, (seedValue G X x:ℝ)) := by
    apply M.draw.le
    intro X _
    exact_mod_cast seed_total G X
  rw [M.draw.const] at h1
  simp_rw [own_pos] at h1
  have he : ∀ x, M.draw.av (M.ticket x) =
      M.draw.av (fun X => (expense (mark X x) (nonmate G X x):ℝ) +
        ∑ y ∈ G.neighborFinset x, M.portion x y X) :=
    fun x => M.draw.eq fun _ h => M.ticket_eq x (M.mem_pop.mp h)
  simp_rw [sum_add_distrib,M.draw.add,
    M.draw.sum _ (fun x X => (expense (mark X x) (nonmate G X x):ℝ)),
    M.draw.sum _ (fun x X => ∑ y ∈ G.neighborFinset x, (directional G X x y:ℝ))] at h1
  have h2 := M.all_edges hd
  simp_rw [he,M.draw.add,sum_add_distrib]
  refine h1.trans (add_le_add le_rfl ?_)
  have h3 : ∀ x, M.draw.av (fun X => ∑ y ∈ G.neighborFinset x, (directional G X x y:ℝ)) =
      ∑ y ∈ G.neighborFinset x, M.draw.av (fun X => (directional G X x y:ℝ)) :=
    fun x => M.draw.sum _ (fun y X => (directional G X x y:ℝ))
  have h4 : ∀ x, M.draw.av (fun X => ∑ y ∈ G.neighborFinset x, M.portion x y X) =
      ∑ y ∈ G.neighborFinset x, M.draw.av (fun X => M.portion x y X) :=
    fun x => M.draw.sum _ (fun y X => M.portion x y X)
  simp_rw [h3,h4]
  exact h2

#print axioms seed_expect
end
end WoW389.Anchor.Mates
