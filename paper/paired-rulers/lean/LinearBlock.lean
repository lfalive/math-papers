import MirrorPair
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

def once (S : Finset ι) := ∑ i ∈ S, tick i

lemma once_at (S : Finset ι) (i : ι) :
    once S i = if i ∈ S then 1 else 0 := by
  simp [once,tick_at]

lemma once_degree (S : Finset ι) : (once S).degree = S.card := by
  simp [once,map_sum]

def lin (S : Finset ι) (a : ι → ℝ) : Pol ι :=
  ∑ i ∈ S, C (a i)*X i

def rev (S : Finset ι) (a : ι → ℝ) : Pol ι :=
  ∑ i ∈ S, monomial (once (S.erase i)) (a i)

lemma linear_mirror (S : Finset ι) (a : ι → ℝ) :
    Mirror (once S) (lin S a) (rev S a) := by
  have sub (T : Finset ι) (ht : T ⊆ S) :
      Mirror (once S) (lin T a) (∑ i ∈ T, monomial (once (S.erase i)) (a i)) := by
    induction T using Finset.induction with
    | empty =>
      simpa [lin] using (Mirror.atom (once S) 0 0)
    | @insert i T hi ih =>
      have hi' := ht (mem_insert_self _ _)
      rw [lin,sum_insert hi,sum_insert hi,scaled]
      apply Mirror.plus _ (ih (fun _ hx => ht (mem_insert_of_mem hx)))
      have he : tick i + once (S.erase i) = once S := add_sum_erase S tick hi'
      exact he ▸ Mirror.atom (tick i) (once (S.erase i)) (a i)
  exact sub S (Subset.refl _)

lemma linear_bounds (S : Finset ι) (a : ι → ℝ) :
    (lin S a).totalDegree ≤ 1 ∧ (rev S a).totalDegree ≤ S.card - 1 := by
  constructor
  · apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i hi
  apply (totalDegree_monomial_le _ _).trans
  change (once (S.erase i)).degree ≤ _
  rw [once_degree,card_erase_of_mem hi]

lemma eval_lin (S : Finset ι) (a x : ι → ℝ) :
    eval x (lin S a) = ∑ i ∈ S, a i*x i := by simp [lin]

lemma lin_ne {S : Finset ι} {a : ι → ℝ} {i : ι} (hi : i ∈ S) (ha : a i ≠ 0) :
    lin S a ≠ 0 := by
  intro he
  have hh := congrArg (eval (fun k => if i=k then (1:ℝ) else 0)) he
  simp [eval_lin,hi,ha] at hh

theorem Pay.linear {S : Finset ι} {a : ι → ℝ} {i : ι} (hi : i ∈ S) (ha : a i ≠ 0) (u : ℝ) :
    Pay (once S) (fun x => (∑ i ∈ S, a i*x i) ≠ u) := by
  obtain ⟨h1,h2⟩ := linear_bounds S a
  refine ⟨(lin S a + C (-u))*rev S a,_,_,linear_mirror S a,lin_ne hi ha,?_,?_⟩
  · have hc : 0 < S.card := card_pos.mpr ⟨_,hi⟩
    rw [once_degree]
    exact (show 1 + (S.card-1) = S.card by omega) ▸
      (Lead.affine h1 (-u)).mul (Lead.self h2)
  intro x hx he
  apply hx
  rw [map_mul,map_add,eval_C,eval_lin,he,add_neg_cancel,zero_mul]

#print axioms linear_mirror
#print axioms Pay.linear
end
end JointGrid.Multi
