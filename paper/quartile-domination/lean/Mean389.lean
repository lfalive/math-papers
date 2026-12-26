import Expense389
open SimpleGraph Finset
namespace WoW389.Batch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def due (r : ℝ) (k d : ℕ) : ℝ :=
  if 3 ≤ d then r^d * ((3*(k:ℝ)-2)*r +
    (3*(k:ℝ)-2*(min k d:ℕ))*d*(1-r)) else 0

theorem avg_one (t : ℕ) (ht : t ≤ 50) (A : Finset V) :
    avg (fun x => ind (hits t A x = 1)) = (A.card:ℝ)*(1-rate t)*rate t^(A.card-1) := by
  have he : ∀ x, ind (hits t A x = 1) = ind (hits t A x < 2) - ind (hits t A x = 0) := by
    intro x
    unfold ind
    split_ifs <;> first | norm_num; done | omega
  simp_rw [he]
  rw [avg_sub,avg_ltTwo t ht,avg_zero t ht,ltTwo]
  ring

theorem avg_bill (t k : ℕ) (ht : t ≤ 50) (v : V) :
    avg (fun x => bill G k (seed t x) v) = due (rate t) k (G.degree v) := by
  by_cases hv : 3 ≤ G.degree v
  · have hm : v ∉ G.neighborFinset v := by simp
    have hx : ∀ x, ind (v ∈ zeroRows G (seed t x)) =
        ind ((x v).val < t)*ind (hits t (G.neighborFinset v) x = 0) := by
      intro x
      rw [← ind_mul]
      apply ind_congr
      rw [zeroRows,mem_filter,cnt_seed]
      simp [hv,seed,and_comm]
    have hy : ∀ x, ind (v ∈ oneRows G (seed t x)) =
        ind ((x v).val < t)*ind (hits t (G.neighborFinset v) x = 1) := by
      intro x
      rw [← ind_mul]
      apply ind_congr
      rw [oneRows,mem_filter,cnt_seed]
      simp [hv,seed,and_comm]
    simp_rw [bill,hx,hy]
    rw [avg_add,avg_scale,avg_scale,
      avg_below v t ht (fun x => ind (hits t (G.neighborFinset v) x = 0))
        (by intro x c; simp only [hits_skip hm]),
      avg_below v t ht (fun x => ind (hits t (G.neighborFinset v) x = 1))
        (by intro x c; simp only [hits_skip hm]),avg_zero t ht,avg_one t ht,
      card_neighborFinset_eq_degree,due,ite_eq_left hv]
    have he : rate t^(G.degree v-1)*rate t = rate t^(G.degree v) := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    linear_combination (3*(k:ℝ)-2*(min k (G.degree v):ℕ)) * (G.degree v) * (1-rate t) * he
  · simp [bill,zeroRows,oneRows,hv,ind,avg_const,due]

theorem batch (t k : ℕ) (ht : t ≤ 50) (hk : 0 < k) :
    3*(k:ℝ)*gamma G ≤
      (3*(k:ℝ)*(1-rate t)+2*rate t)*(Fintype.card V:ℝ) +
       3*(k:ℝ)*(low G).card*rate t + ∑ v, due (rate t) k (G.degree v) := by
  have hh := avg_mono (f := fun _ : World V => 3*(k:ℝ)*gamma G)
    (g := fun x => (3*(k:ℝ)-2)*(seed t x).card + 2*(Fintype.card V:ℝ) +
       3*(k:ℝ)*(low G \ seed t x).card + ∑ v, bill G k (seed t x) v)
    (fun x => cost G (seed t x) hk)
  rw [avg_const,avg_add,avg_add,avg_add,avg_const,avg_scale,avg_scale,low_bill G t ht,
    avg_seed t ht,avg_sum univ (fun v x => bill G k (seed t x) v)] at hh
  simp_rw [avg_bill G t k ht] at hh
  linarith only [hh]

end
end WoW389.Batch
#print axioms WoW389.Batch.batch
