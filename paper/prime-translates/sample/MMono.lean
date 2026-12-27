import MSeries

open Finset Real Filter PrimePairSieve PrimePairSieve.Critical
open scoped Topology
noncomputable section
namespace Pool

variable {S T : Finset ℕ} {K : ℝ} {q : ℕ}

lemma affine (x y : ℝ) : exp x + (y-1) * (x*exp x) ≤ exp (y*x) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (y*x-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel] at h
  linarith only [h]

def mass (S : Finset ℕ) (K : ℝ) (n : ℕ) :=
  if Even n then Real.exp (-K*model S n) else 0

lemma total (S : Finset ℕ) (K : ℝ) :
    euler S K = (∑ n ∈ range (period S), mass S K n)/(period S:ℝ) := by
  simp only [euler,evenReps,sum_filter,mass]

lemma mass_mod (ht : 2 ∈ S) (K : ℝ) (n : ℕ) :
    mass S K (n % period S) = mass S K n := by
  simp only [mass,Nat.even_iff,Nat.mod_mod_of_dvd _ (factor ht),model,tens_mod]

lemma enlarge (hs : Good S) (ht : 2 ∈ S) (hp : q.Prime) (hq : q ∉ S) (K : ℝ) :
    euler S K ≤ euler (insert q S) K := by
  have e : period (insert q S) = q*period S := prod_insert hq
  have hd : (0:ℝ) < period S := Nat.cast_pos.mpr (positive hs)
  have hr : (0:ℝ) < q := Nat.cast_pos.mpr hp.pos
  rw [total,total,e,Nat.cast_mul,div_le_div_iff₀ hd (mul_pos hr hd),← mul_assoc,
      mul_le_mul_iff_left₀ hd,mul_comm]
  have hj := joint q (period S) hp.pos (positive hs) (away hs hp hq)
    (fun _ => 1) (mass S K)
  simp only [mass_mod ht,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at hj
  rw [← hj]
  have hz := joint q (period S) hp.pos (positive hs) (away hs hp hq)
    (fun i => loc q i-1) (fun n => (-K*model S n)*mass S K n)
  simp only [mass_mod ht,model,tens_mod,sum_sub_distrib,local_first hp,
    sum_const,card_range,nsmul_eq_mul,mul_one,sub_self,zero_mul] at hz
  refine le_trans (le_of_eq (add_zero _).symm) ?_
  rw [← hz,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  by_cases hn : Even n
  · simp only [mass,hn,↓reduceIte,model,tens,prod_insert hq]
    rw [mul_left_comm (-K)]
    exact affine _ _
  · simp [mass,hn]

lemma increasing (hs : Good S) (ht : 2 ∈ S) (hu : Good T) (h : S ⊆ T) (K : ℝ) :
    euler S K ≤ euler T K := by
  suffices hh : ∀ U, Good U → euler S K ≤ euler (S ∪ U) K by
    simpa only [union_eq_right.mpr h] using hh T hu
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    intro hu'
    have hU : Good U := fun p hv => hu' p (mem_insert_of_mem hv)
    have hT : Good (S ∪ U) := fun p hv => (mem_union.mp hv).elim (hs p) (hU p)
    rw [union_insert]
    by_cases hx : a ∈ S ∪ U
    · rw [insert_eq_of_mem hx]
      exact ih hU
    exact (ih hU).trans (enlarge hT (mem_union_left _ ht) (hu' a (mem_insert_self a _)) hx K)

end Pool
