import Drawing389
import RootDP389

/-! Mean number of internal arcs charged to vertices of degrees five or six. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section

def overhead (d : ℕ) := if d=5 then 12200 else if d=6 then 5732 else 0

theorem penalty {d u : ℕ} {b : ℝ} (h : b ≤ (u:ℝ)*2)
    (hk : b ≤ ((d-u:ℕ):ℝ) * prob (cap d)) :
    DP.rate d * b ≤ prob (overhead d) := by
  have ha : u ≤ 1 → b ≤ 2 := by
    intro hu
    have hr : (u:ℝ) ≤ 1 := by exact_mod_cast hu
    linarith only [h,hr]
  by_cases h5 : d = 5
  · subst d
    have h0 : b ≤ 2 := by
      by_cases hu : u ≤ 1
      · exact ha hu
      have hr : ((5-u:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show 5-u ≤ 3 by omega)
      rw [show cap 5 = 564070 by decide +kernel] at hk
      norm_num [prob,P] at hk
      linarith only [hk,hr]
    norm_num [DP.rate,DP.fee,prob,overhead,P]
    linarith only [h0]
  by_cases h6 : d = 6
  · subst d
    have h0 : b ≤ 2866/1000 := by
      by_cases hu : u ≤ 1
      · linarith only [ha hu]
      have hr : ((6-u:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show 6-u ≤ 4 by omega)
      rw [show cap 6 = 716489 by decide +kernel] at hk
      norm_num [prob,P] at hk
      linarith only [hk,hr]
    norm_num [DP.rate,DP.fee,prob,overhead,P]
    linarith only [h0]
  simp [DP.rate,DP.fee,h5,h6,prob,overhead]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V} {x : V}

theorem restrict_plan (F : Finset V) (x : V) :
    ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset x, plan G F y z =
    ∑ y ∈ near G F x, ∑ z ∈ G.neighborFinset x \ near G F x, plan G F y z := by
  have h1 := near_sub G F x
  refine (sum_subset h1 ?_).symm.trans (sum_congr rfl ?_)
  · intro y hy hn
    apply sum_eq_zero
    intro z _
    exact plan_off G (fun h => hn (mem_filter.mpr ⟨hy,h.2.1⟩))
  · intro y _
    symm
    apply sum_subset sdiff_subset
    intro z hz hn
    exact plan_off G fun h => hn (mem_sdiff.mpr
      ⟨hz,fun hq => h.2.2.2.1 ((mem_near G).mp hq).2⟩)

theorem inner_row (F : Finset V) (x : V) :
    ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset x, plan G F y z ≤
      ((near G F x).card:ℝ)*2 := by
  rw [restrict_plan,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  apply le_trans _ (bound_plan G F y)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => plan_nn G F _ _)

theorem inner_col (ht : tight G F) (hx : live G F x) :
    ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset x, plan G F y z ≤
       ((G.degree x-(near G F x).card:ℕ):ℝ)*prob (cap (G.degree x)) := by
  have hd : (G.neighborFinset x \ near G F x).card =
      G.degree x-(near G F x).card := by
    rw [card_sdiff_of_subset (near_sub G _ _),card_neighborFinset_eq_degree]
  rw [restrict_plan,sum_comm,← hd,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  apply le_trans (total_plan G F _ z)
  rw [prob,prob,div_le_div_iff_of_pos_right Ppos]
  exact_mod_cast near_cap G ht hx

variable {T : Type} {B : Pool T} {D : T → Net V}

theorem Mixture.mean_overhead (h : Mixture G F B D) (ht : tight G F) (hx : live G F x) :
    DP.rate (G.degree x) * B.av (fun i => (count (D i) (G.neighborFinset x):ℝ)) ≤
      prob (overhead (G.degree x)) := by
  rw [h.mean_count G]
  exact penalty (inner_row G F x) (inner_col G ht hx)

#print axioms Mixture.mean_overhead
end
end WoW389.Lottery
