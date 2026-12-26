import Drop389
open Finset SimpleGraph
namespace WoW389
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem avg_seed (t : ℕ) (ht : t ≤ 50) :
    avg (fun x : World V => ((seed t x).card : ℝ)) = (Fintype.card V : ℝ)*(1-rate t) := by
  unfold seed
  simp_rw [← ind_sum]
  rw [avg_sum univ (fun u x => ind (t ≤ (x u).val))]
  have hh : ∀ u : V, avg (fun x : World V => ind (t ≤ (x u).val)) = 1-rate t := by
    intro u
    simpa only [mul_one,avg_const] using avg_above u t ht (fun _ => 1) (fun _ _ => rfl)
  simp_rw [hh]
  simp
  ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem avg_shed (a : Tag) :
    (∑ u, score G (a.val+1) u)/50 ≤ avg (fun x => ((shed G a x).card : ℝ)) := by
  unfold shed
  simp_rw [← ind_sum,ind_mul]
  rw [avg_sum univ (fun u x => ind (x u = a) * ind (permit G (a.val+1) u x))]
  rw [div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro u _
  rw [avg_isolate u (fun x => ind (permit G (a.val+1) u x)) (fun c => ind (c = a))
      (permit_update G _ _),single_tag]
  linarith [avg_permit G (a.val+1) a.isLt u]

def fee (d : ℕ) : ℝ := if 3 ≤ d then rate 41 * ltTwo 41 d else 0

theorem avg_repair :
    avg (fun x => ((repair G 41 x).card : ℝ)) = ∑ u, fee (G.degree u) := by
  unfold repair
  simp_rw [← ind_sum]
  rw [avg_sum univ (fun u x => ind (3 ≤ G.degree u ∧ (x u).val < 41 ∧
      hits 41 (G.neighborFinset u) x < 2))]
  apply sum_congr rfl
  intro u _
  by_cases h : 3 ≤ G.degree u
  · simp only [h,true_and,fee,↓reduceIte,ind_mul]
    have hu : u ∉ G.neighborFinset u := by simp
    rw [avg_below u 41 (by decide)
      (fun x => ind (hits 41 (G.neighborFinset u) x < 2)) (by
        intro x c; simp only [hits_skip hu]),avg_ltTwo _ (by decide),card_neighborFinset_eq_degree]
  · simp [ind,h,fee,avg_const]

theorem budget :
    (gamma G : ℝ) + (∑ u, score G 42 u)/50 + (∑ u, score G 43 u)/50 ≤
      (Fintype.card V : ℝ)*(1-rate 41) + (low G).card + ∑ u, fee (G.degree u) := by
  have h := avg_mono
    (f := fun x => (gamma G : ℝ) + (shed G 41 x).card + (shed G 42 x).card)
    (g := fun x => ((seed 41 x).card : ℝ) + (low G).card + (repair G 41 x).card)
    (fun x => by exact_mod_cast cost G x)
  rw [avg_add,avg_add,avg_const,avg_add,avg_add,avg_const,avg_seed 41 (by decide),avg_repair] at h
  exact le_trans (add_le_add (add_le_add le_rfl (avg_shed G 41)) (avg_shed G 42)) h

end
end WoW389
#print axioms WoW389.budget
