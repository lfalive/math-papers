import MLimit

open Finset Real Filter CoverBound PrimePairSieve PrimePairSieve.Banks
open scoped Topology
noncomputable section
namespace Pool

def profile (d : ℕ) (A : Finset (Finset ℕ)) (K : ℝ) := ∑ S ∈ A, term d S K

def score (X : ℕ) (P : Finset ℕ) (k : ℕ) :=
  ∑ n ∈ targets X, survival (shifts X) P k n ^ k

variable {P : ℕ → Finset ℕ} {k : ℕ → ℕ} {K r : ℝ} {A : Finset (Finset ℕ)} {d : ℕ}

lemma reserve (hr : r < profile d A K) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop,
      r < ∑ S ∈ A, (S.card:ℝ)*(1/d-1/(X:ℝ))*exp (-K*(rate d S+b)) := by
  have hi : Tendsto (fun i : ℕ => 1/(i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun i : ℕ =>
      ∑ S ∈ A, weight d S*exp (-K*(rate d S+1/(i:ℝ)))) atTop (𝓝 (profile d A K)) := by
    apply tendsto_finsetSum
    intro S _
    have he : Tendsto (fun i : ℕ => rate d S + 1/(i:ℝ)) atTop (𝓝 (rate d S)) := by
      simpa only [add_zero] using hi.const_add (rate d S)
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul he).rexp
  obtain ⟨i,hr',hh⟩ := ((hv.eventually_const_lt hr).and (eventually_gt_atTop 0)).exists
  refine ⟨1/(i:ℝ),by positivity,?_⟩
  refine Tendsto.eventually_const_lt hr' ?_
  apply tendsto_finsetSum
  intro S _
  have he : Tendsto (fun X : ℕ => 1/(d:ℝ)-1/(X:ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
    simpa only [sub_zero] using hi.const_sub (1/(d:ℝ))
  exact (tendsto_const_nhds.mul he).mul tendsto_const_nhds

theorem estimate (H : Sequence P k K) (hd : Even d) (h : ∀ S ∈ A, Shell d S)
    (hs : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T) (hr : r < profile d A K) :
    ∀ᶠ X : ℕ in atTop, r * X ≤ score X (P X) (k X) := by
  obtain ⟨b,hb,ht⟩ := reserve hr
  have hv : ∀ᶠ X : ℕ in atTop, ∀ S ∈ A, (rows X d S).card * exp (-K*(rate d S+b)) ≤
      ∑ n ∈ rows X d S, survival (shifts X) (P X) (k X) n ^ k X := by
    rw [eventually_all_finset]
    exact fun S hS => block_score H (h S hS) (lt_add_of_pos_right _ hb)
  filter_upwards [ht,hv,eventually_gt_atTop 0] with X he hx hx'
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr hx'
  have hdis : Set.PairwiseDisjoint (A : Set (Finset ℕ)) (rows X d) := by
    intro S hS T hT hst
    rw [Function.onFun,disjoint_left]
    exact fun n hn ht => disjoint_left.mp (hs S hS T hT hst)
      ((h S hS).mem.mp hn).2 ((h T hT).mem.mp ht).2
  have hsub : A.biUnion (rows X d) ⊆ targets X := by
    intro n hn
    obtain ⟨S,hS,hn⟩ := mem_biUnion.mp hn
    exact (h S hS).sub hd hn
  apply le_trans (mul_le_mul_of_nonneg_right he.le hx0.le)
  unfold score
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => pow_nonneg (surv _ _ _ _).1 _))
  rw [sum_biUnion hdis,sum_mul]
  refine sum_le_sum fun S hS => le_trans ?_ (hx S hS)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((h S hS).size X) (exp_pos _).le)
  have hd0 : (0:ℝ)<d := Nat.cast_pos.mpr (h S hS).pos
  field_simp

end Pool
