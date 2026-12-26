import Inside389
import Interp389

/-! Total charges for excluded neighbours and internal edges. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V}

theorem tiny_sum (ht : tight G F) {d : ℕ} (hd : d ≤ 4) :
    ∑ v ∈ active G F, (tiny G F v d).card ≤ mult G := by
  let S := (active G F).filter fun u => G.degree u = d
  have he : ∀ v, tiny G F v d = S.filter (G.Adj v) := by
    intro v
    ext u
    simp [S,active,tiny,near,and_comm,and_assoc]
  have hf : ∀ u, ((active G F).filter fun v => G.Adj v u) = near G F u := by
    intro u
    ext v
    simp [active,near,adj_comm,and_comm]
  have hk : S.card ≤ mult G := by
    apply le_trans _ (freq_le G d)
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have hm : ∀ u ∈ S, (near G F u).card ≤ 1 := fun u hu => by
    obtain ⟨hu,h⟩ := mem_filter.mp hu
    exact tiny_degree G ht ((active_mem G).mp hu) (h.le.trans hd)
  have eq : ∑ v ∈ active G F, (tiny G F v d).card =
      ∑ u ∈ S, (near G F u).card := by
    simp_rw [he,← hf,card_filter]
    rw [sum_comm]
  rw [eq]
  simpa using (sum_le_sum hm).trans (by simpa using hk : (∑ _ ∈ S, (1:ℕ)) ≤ mult G)

theorem fine_sum (ht : tight G F) :
    ∑ v ∈ active G F, fine (smallN G F v) ≤ 4600 * mult G := by
  simp only [fine,smallN,← mul_sum,sum_add_distrib]
  have h1 := tiny_sum G ht (show 3 ≤ 4 by decide)
  have h2 := tiny_sum G ht (show 4 ≤ 4 by decide)
  omega

omit [DecidableEq V] in
theorem overhead_sum : ∑ v, overhead (G.degree v) ≤ 17932 * mult G := by
  have he : ∀ d, overhead d =
      (if d=5 then 12200 else 0) + (if d=6 then 5732 else 0) := by
    intro d
    unfold overhead
    split
    · subst d; decide
    · simp
  have hf : ∀ d c : ℕ,
      ∑ v, (if G.degree v=d then c else 0) = freq G d*c := by
    intro d c; rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]; rfl
  simp_rw [he,sum_add_distrib,hf]
  have h1 := freq_le G 5
  have h2 := freq_le G 6
  omega

def extra (F : Finset V) (v : V) := overhead (G.degree v) +
  if live G F v then fine (smallN G F v) else 0

theorem extra_sum (ht : tight G F) : ∑ v, extra G F v ≤ 22532 * mult G := by
  unfold extra
  rw [sum_add_distrib,← sum_filter]
  refine (add_le_add (overhead_sum G) (fine_sum G ht)).trans ?_
  rw [← add_mul]

theorem extra_total (ht : tight G F) :
    (P:ℝ) * ∑ v, prob (extra G F v) ≤ 22532 * (mult G:ℝ) := by
  rw [mul_sum]
  simp_rw [prob,mul_div_cancel₀ _ Ppos.ne',← Nat.cast_sum]
  exact_mod_cast extra_sum G ht

#print axioms extra_total
end
end WoW389.Lottery
