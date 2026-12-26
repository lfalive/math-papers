import GridCost
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

def tick (i : ι) : Index ι := Finsupp.single i 1

@[simp] lemma tick_degree (i : ι) : (tick i).degree=1 := Finsupp.degree_single _ _

lemma tick_at (i j : ι) : tick i j = if i=j then 1 else 0 := Finsupp.single_apply

lemma scaled (i : ι) (a : ℝ) :
    (C a * X i : Pol ι) = monomial (tick i) a := by
  simpa only [pow_one,tick] using (C_mul_X_pow_eq_monomial (s:=i) (a:=a) (n:=1))

def pairPoly (i j : ι) (a b : ℝ) : Pol ι := C a * X i + C b * X j

lemma pair_mirror (i j : ι) (a b : ℝ) :
    Mirror (tick i + tick j) (pairPoly i j a b) (pairPoly j i a b) := by
  unfold pairPoly
  simp only [scaled]
  apply Mirror.plus (Mirror.atom _ _ _)
  rw [add_comm]
  exact Mirror.atom _ _ _

lemma pair_degree (i j : ι) (a b : ℝ) : (pairPoly i j a b).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_mul _ _).trans (by simp)) ((totalDegree_mul _ _).trans (by simp))

lemma pair_ne {i j : ι} (h : i ≠ j) {a b : ℝ} (ha : a ≠ 0) : pairPoly i j a b ≠ 0 := by
  intro he
  have hh := congrArg (eval (fun k => if i=k then (1:ℝ) else 0)) he
  simp [pairPoly,h,ha] at hh

theorem Pay.pair {i j : ι} (h : i ≠ j) {a b : ℝ} (ha : a ≠ 0) (u v : ℝ) :
    Pay (tick i + tick j) (fun x => a*x i + b*x j ≠ u ∧ a*x j + b*x i ≠ v) := by
  refine ⟨(pairPoly i j a b + C (-u)) * (pairPoly j i a b + C (-v)),
    _,_,pair_mirror i j a b,pair_ne h ha,?_,?_⟩
  · rw [map_add,tick_degree,tick_degree]
    exact (Lead.affine (pair_degree _ _ _ _) _).mul (Lead.affine (pair_degree _ _ _ _) _)
  intro x hx
  simp only [pairPoly,map_mul,map_add,eval_C,eval_X] at hx
  exact ⟨fun e => left_ne_zero_of_mul hx (by rw [e,add_neg_cancel]),
    fun e => right_ne_zero_of_mul hx (by rw [e,add_neg_cancel])⟩

#print axioms pair_mirror
#print axioms Pay.pair
end
end JointGrid.Multi
